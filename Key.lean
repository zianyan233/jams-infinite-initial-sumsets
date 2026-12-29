import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

/-! Finite-cylinder fusion for KMRR 8.1. The analytic input is explicit,
not linked to any external project. Indices start at zero. -/
namespace InitialSums
open Finset

abbrev Vertex := Finset ℕ
abbrev Box := Finset (Vertex × ℤ)
abbrev Rows := ℕ → Finset ℤ

def up (m : ℕ) (v : Box) : Box := v.image fun p => (insert m p.1, p.2)
def fill (i : ℕ) (b : ℤ) (v : Box) : Box :=
  v ∪ (v.filter fun p => i ∈ p.1).image fun p => (p.1.erase i, p.2 + b)

/-- Local rules only. Read "atW" as truth at the distinguished cube and
"pos" as positive measure of a cylinder. Both reject out-of-range tests. -/
structure Rules (A : Set ℤ) where
  D : ℕ → Type
  atW : {m : ℕ} → D m → Vertex → ℤ → Prop
  pos : {m : ℕ} → D m → Box → Prop
  root : ∀ {m} (d : D m) t, atW d ∅ t → t ∈ A
  start : ∃ d : D 0, pos d {(∅, 0)}
  extend : ∀ {m} (d : D m) (v : Box), pos d v →
    ∃ e : D (m+1), (∀ S t, atW d S t → atW e S t) ∧
      (∀ p ∈ up m v, atW e p.1 p.2) ∧ pos e (up m v)
  returns : ∀ {m} (d : D m) (i : ℕ), i < m → ∀ u v : Box,
    (∀ p ∈ u, atW d p.1 p.2) → pos d v →
    {b : ℤ | (∀ p ∈ fill i b u, atW d p.1 p.2) ∧ pos d (fill i b v)}.Infinite

inductive Reach (F : Rows) : ℕ → Vertex → ℤ → Prop
  | zero : Reach F 0 ∅ 0
  | hole {k S t} : Reach F k S t → Reach F (k+1) (insert k S) t
  | term {k S t b} : Reach F k S t → b ∈ F k → Reach F (k+1) S (t+b)

theorem bound {F : Rows} {k S t} (h : Reach F k S t) {j} (hj : j ∈ S) : j < k := by
  induction h with
  | zero => simp at hj
  | @hole k S t h ih =>
    rcases mem_insert.mp hj with rfl | hj
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih hj)
  | term _ _ ih => exact Nat.lt_succ_of_lt (ih hj)

def put (F : Rows) (i : ℕ) (b : ℤ) : Rows := fun j =>
  if j = i then insert b (F j) else F j

theorem strip {F : Rows} {i b k S t} (h : Reach (put F i b) k S t) :
    Reach F k S t ∨
    ∃ R s, Reach F k R s ∧ i ∈ R ∧ R.erase i = S ∧ s+b = t := by
  induction h with
  | zero => exact .inl .zero
  | @hole k S t _ ih =>
    rcases ih with h | ⟨R,s,h,hi,rfl,rfl⟩
    · exact .inl (.hole h)
    · have hik := bound h hi
      exact .inr ⟨insert k R,s,.hole h,mem_insert_of_mem hi,
        erase_insert_of_ne (Nat.ne_of_lt hik).symm,rfl⟩
  | @term k S t c h hc ih =>
    have casesC : c ∈ F k ∨ (k = i ∧ c = b) := by
      unfold put at hc
      split at hc
      · rcases mem_insert.mp hc with rfl | hc
        · exact .inr ⟨by assumption,rfl⟩
        · exact .inl hc
      · exact .inl hc
    rcases casesC with hc | ⟨rfl,rfl⟩
    · rcases ih with h' | ⟨R,s,h',hi,rfl,rfl⟩
      · exact .inl (.term h' hc)
      · exact .inr ⟨R,s+c,.term h' hc,hi,rfl,by omega⟩
    · rcases ih with h' | ⟨R,s,h',hi,_⟩
      · exact .inr ⟨insert k S,t,.hole h',mem_insert_self _ _,
          erase_insert (fun hk => Nat.lt_irrefl _ (bound h hk)),rfl⟩
      · exact False.elim (Nat.lt_irrefl _ (bound h' hi))

theorem cover {F : Rows} {k i b} {v : Box}
    (hv : ∀ S t, Reach F k S t → (S,t) ∈ v) :
    ∀ S t, Reach (put F i b) k S t → (S,t) ∈ fill i b v := by
  intro S t h
  rcases strip h with h' | ⟨R,s,h',hi,rfl,rfl⟩
  · exact mem_union_left _ (hv _ _ h')
  · exact mem_union_right _ (mem_image.mpr ⟨(R,s),mem_filter.mpr ⟨hv _ _ h',hi⟩,rfl⟩)

variable {A : Set ℤ} (C : Rules A)
structure Live (m : ℕ) (F : Rows) : Prop where
  tail : ∀ j, m ≤ j → F j = ∅
  witness : ∃ (d : C.D m) (u v : Box),
    (∀ p ∈ u, C.atW d p.1 p.2) ∧ C.pos d v ∧
    (∀ k, 0 < k → k ≤ m → ∀ S t, Reach F k S t → (S,t) ∈ u) ∧
    (∀ S t, Reach F m S t → (S,t) ∈ v)

variable {C} {m : ℕ} {F : Rows}

theorem beginLive (C : Rules A) : Live C 0 (fun _ => ∅) := by
  obtain ⟨d,hd⟩ := C.start
  refine ⟨fun _ _ => rfl,d,∅,{(∅,0)},by simp,hd,?_,?_⟩
  · intro k hk h; omega
  · intro S t h; cases h; simp

theorem grow (h : Live C m F) : Live C (m+1) F := by
  obtain ⟨d,u,v,hu,hv,old,last⟩ := h.witness
  obtain ⟨e,bot,top,hp⟩ := C.extend d v hv
  have newlast : ∀ S t, Reach F (m+1) S t → (S,t) ∈ up m v := by
    intro S t r
    cases r with
    | hole hr => exact mem_image.mpr ⟨(_, _),last _ _ hr,rfl⟩
    | term _ hb => rw [h.tail m (Nat.le_refl _)] at hb; simp at hb
  refine ⟨fun j hj => h.tail j (by omega),e,u ∪ up m v,up m v,?_,hp,?_,newlast⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact bot _ _ (hu _ hp)
    · exact top _ hp
  · intro k hk hkm S t r
    by_cases h' : k ≤ m
    · exact mem_union_left _ (old k hk h' S t r)
    · have : k = m+1 := by omega
      subst k
      exact mem_union_right _ (newlast S t r)

theorem addOne (h : Live C m F) {i} (hi : i < m) (N : ℕ) :
    ∃ b : ℤ, (↑N < b ∨ b < -(N : ℤ)) ∧ Live C m (put F i b) := by
  obtain ⟨d,u,v,hu,hv,old,last⟩ := h.witness
  let avoid := (range (N+1)).image (fun n : ℕ => (n : ℤ)) ∪
    (range (N+1)).image (fun n : ℕ => -(n : ℤ))
  obtain ⟨b,⟨hb,hp⟩,out⟩ := (C.returns d i hi u v hu hv).exists_notMem_finset avoid
  refine ⟨b,?_,?_,d,fill i b u,fill i b v,hb,hp,
    fun k hk hkm => cover (old k hk hkm),cover last⟩
  · by_cases hpos : 0 ≤ b
    · left; by_contra hle
      exact out (mem_union_left _ (mem_image.mpr
        ⟨b.toNat,mem_range.mpr (by omega),by omega⟩))
    · right; by_contra hle
      exact out (mem_union_right _ (mem_image.mpr
        ⟨(-b).toNat,mem_range.mpr (by omega),by omega⟩))
  · intro j hj
    simp [put, show j ≠ i by omega, h.tail j hj]

def Far (F : Rows) (N i : ℕ) : Prop :=
  ∃ b ∈ F i, (N : ℤ) < b ∨ b < -(N : ℤ)

theorem sweep (h : Live C m F) (N r : ℕ) (hr : r ≤ m) :
    ∃ G, Live C m G ∧ (∀ i, F i ⊆ G i) ∧ ∀ i < r, Far G N i := by
  induction r with
  | zero => exact ⟨F,h,fun _ => fun _ hx => hx,fun i hi => by omega⟩
  | succ r ih =>
    obtain ⟨G,hG,inc,big⟩ := ih (by omega)
    obtain ⟨b,hb,h'⟩ := addOne hG (i:=r) (by omega) N
    refine ⟨put G r b,h',?_,?_⟩
    · intro i x hx
      have hx' := inc i hx
      unfold put
      split
      · exact mem_insert_of_mem hx'
      · exact hx'
    · intro i hi
      by_cases e : i = r
      · subst i; exact ⟨b,by simp [put],hb⟩
      · obtain ⟨c,hc,hc'⟩ := big i (by omega)
        exact ⟨c,by simp [put,e,hc],hc'⟩

abbrev Stage (C : Rules A) (m : ℕ) := {F : Rows // Live C m F}

theorem advance (s : Stage C m) :
    ∃ t : Stage C (m+1), (∀ i, s.val i ⊆ t.val i) ∧ ∀ i < m+1, Far t.val m i := by
  obtain ⟨G,hg,hg',hf⟩ := sweep (grow s.property) m (m+1) (Nat.le_refl _)
  exact ⟨⟨G,hg⟩,hg',hf⟩

noncomputable def run (C : Rules A) : (m : ℕ) → Stage C m
  | 0 => ⟨_,beginLive C⟩
  | n+1 => Classical.choose (advance (run C n))

theorem stepSpec (C : Rules A) (m : ℕ) :
    (∀ i, (run C m).val i ⊆ (run C (m+1)).val i) ∧
    ∀ i < m+1, Far (run C (m+1)).val m i := by
  simp only [run]
  exact Classical.choose_spec (advance (run C m))

theorem grows (C : Rules A) {l n : ℕ} (h : l ≤ n) (i : ℕ) :
    (run C l).val i ⊆ (run C n).val i := by
  induction n, h using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ n _ ih => exact fun _ hx => (stepSpec C n).1 i (ih hx)

def row (C : Rules A) (i : ℕ) : Set ℤ := {b | ∃ n, b ∈ (run C n).val i}

theorem escape (C : Rules A) (i N : ℕ) :
    ∃ b ∈ row C i, (N : ℤ) < b ∨ b < -(N : ℤ) := by
  obtain ⟨b,hb,far⟩ := (stepSpec C (N+i)).2 i (by omega)
  exact ⟨b,⟨N+i+1,hb⟩,by omega⟩

theorem fusion (C : Rules A) (k : ℕ) (hk : 0 < k) (f : ℕ → ℤ)
    (hf : ∀ i < k, f i ∈ row C i) : (∑ i ∈ range k, f i) ∈ A := by
  have joint : ∀ j ≤ k, ∃ n, j ≤ n ∧
      ∀ l, n ≤ l → Reach (run C l).val j ∅ (∑ i ∈ range j, f i) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0,Nat.le_refl _,fun l _ => ?_⟩
      rw [range_zero,sum_empty]
      exact .zero
    | succ j ih =>
      intro hj
      obtain ⟨n,hn,earlier⟩ := ih (by omega)
      obtain ⟨p,hp⟩ := hf j hj
      refine ⟨n+p+1,by omega,fun l hl => ?_⟩
      rw [sum_range_succ]
      exact .term (earlier l (by omega)) (grows C (l:=p) (n:=l) (by omega) j hp)
  obtain ⟨n,hn,h⟩ := joint k (Nat.le_refl _)
  obtain ⟨d,u,v,hu,_,old,_⟩ := (run C n).property.witness
  exact C.root d _ (hu _ (old k hk hn _ _ (h n (Nat.le_refl _))))

def liftA (A : Set ℕ) : Set ℤ := {z | 0 < z ∧ z.toNat ∈ A}

theorem positiveEscape {P : Set ℕ} (C : Rules (liftA P)) (i N : ℕ) :
    ∃ b ∈ row C i, (N : ℤ) < b := by
  have ex : ∀ j, ∃ b, b ∈ row C j := fun j =>
    let ⟨b,hb,_⟩ := escape C j 0
    ⟨b,hb⟩
  let f := fun j => Classical.choose (ex j)
  let s := ∑ j ∈ range i, f j
  obtain ⟨b,hb,hfar⟩ := escape C i (N+s.toNat)
  let g := fun j => if j = i then b else f j
  have good : ∀ j < i+1, g j ∈ row C j := by
    intro j _
    by_cases h : j = i
    · subst j; simpa [g] using hb
    · simpa [g,h,f] using Classical.choose_spec (ex j)
  have hs : (∑ j ∈ range i, g j) = s := by
    apply sum_congr rfl
    intro j hj
    simp [g, Nat.ne_of_lt (mem_range.mp hj)]
  have hpos : 0 < ∑ j ∈ range (i+1), g j := (fusion C _ (by omega) g good).1
  rw [sum_range_succ,hs,show g i = b by simp [g]] at hpos
  exact ⟨b,hb,by omega⟩

def Answer (P : Set ℕ) : Prop :=
  ∃ B : ℕ → Set ℕ, (∀ i, (B i).Infinite ∧ ∀ x ∈ B i, 0 < x) ∧
    ∀ k : ℕ, 0 < k → ∀ f : ℕ → ℕ, (∀ i < k, f i ∈ B i) →
      (∑ i ∈ range k, f i) ∈ P

theorem fromRules {P : Set ℕ} (C : Rules (liftA P)) : Answer P := by
  let B := fun i => {n : ℕ | 0 < n ∧ (n : ℤ) ∈ row C i}
  refine ⟨B,fun i => ⟨?_,fun _ h => h.1⟩,?_⟩
  · intro hfin
    have bd : ∀ s : Finset ℕ, ∃ N, ∀ x ∈ s, x ≤ N := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0,by simp⟩
      | @insert x s _ ih =>
        obtain ⟨N,hN⟩ := ih
        refine ⟨N+x,fun y hy => ?_⟩
        rcases mem_insert.mp hy with rfl | h
        · omega
        · have := hN y h; omega
    obtain ⟨N,hN⟩ := bd hfin.toFinset
    obtain ⟨b,hb,hbig⟩ := positiveEscape C i N
    have hmem : b.toNat ∈ B i := ⟨by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact hb⟩
    have := hN b.toNat (hfin.mem_toFinset.mpr hmem)
    omega
  · intro k hk f hf
    have h := (fusion C k hk (fun j => (f j : ℤ)) (fun i hi => (hf i hi).2)).2
    have castSum : ∀ n, (∑ j ∈ range n, (f j : ℤ)) = ↑(∑ j ∈ range n, f j) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ,sum_range_succ,ih,Int.natCast_add]
    rw [castSum,Int.toNat_natCast] at h
    exact h

/-- Arbitrarily long intervals with relative density at least 1/q. -/
def PositiveUBD (P : Set ℕ) : Prop := by
  classical
  exact ∃ q : ℕ, 0 < q ∧ ∀ L : ℕ, ∃ a n : ℕ, L < n ∧
    n ≤ q * ((range n).filter fun j => a+j+1 ∈ P).card

/- A point records all integer visits to E at every vertex. Invalid vertices
are false. The three local analytic inputs are correspondence, almost-everywhere
extension with a prescribed marginal, and simultaneous face return. -/
abbrev Point := Vertex → ℤ → Prop

def cyl (v : Box) : Set Point := {x | ∀ p ∈ v, x p.1 p.2}
def face (i : ℕ) (b : ℤ) (x : Point) (v : Box) : Prop :=
  ∀ p ∈ v, i ∈ p.1 → x (p.1.erase i) (p.2+b)
def topFace (m : ℕ) (x : Point) : Point :=
  fun S t => S ⊆ range m ∧ x (insert m S) t

theorem fill_eq (i : ℕ) (b : ℤ) (v : Box) :
    cyl (fill i b v) = {x | x ∈ cyl v ∧ face i b x v} := by
  apply Set.ext
  intro x
  constructor
  · intro h
    refine ⟨fun p hp => h p (mem_union_left _ hp),?_⟩
    intro p hp hi
    exact h _ (mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hi⟩,rfl⟩))
  · rintro ⟨hv,hf⟩ p hp
    rcases mem_union.mp hp with hp | hp
    · exact hv p hp
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact hf q (mem_filter.mp hq).1 (mem_filter.mp hq).2

theorem top_pull {m : ℕ} {v : Box} {x : Point}
    (h : topFace m x ∈ cyl v) : x ∈ cyl (up m v) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact (h q hq).2

structure Dynamics (A : Set ℤ) where
  D : ℕ → Type
  w : {m : ℕ} → D m → Point
  large : {m : ℕ} → D m → Set Point → Prop
  mono : ∀ {m} (d : D m) {V W}, V ⊆ W → large d V → large d W
  anchor : ∀ {m} (d : D m) t, w d ∅ t → t ∈ A
  base : ∃ d : D 0, large d {x | x ∅ 0}
  stack : ∀ {m} (d : D m) (V : Set Point), large d V →
    ∃ e : D (m+1), (∀ S t, w d S t → w e S t) ∧ topFace m (w e) ∈ V ∧
      ∀ W, large d W → large e {x | topFace m x ∈ W}
  simultaneous : ∀ {m} (d : D m) (i : ℕ), i < m → ∀ u v : Box,
    w d ∈ cyl u → large d (cyl v) →
    {b : ℤ | face i b (w d) u ∧
      large d {x | x ∈ cyl v ∧ face i b x v}}.Infinite

def toRules {A : Set ℤ} (H : Dynamics A) : Rules A where
  D := H.D
  atW := H.w
  pos := fun d v => H.large d (cyl v)
  root := H.anchor
  start := by
    obtain ⟨d,h⟩ := H.base
    refine ⟨d,H.mono d ?_ h⟩
    intro x hx p hp
    rw [mem_singleton.mp hp]
    exact hx
  extend := by
    intro m d v hv
    obtain ⟨e,he,top,marg⟩ := H.stack d (cyl v) hv
    exact ⟨e,he,top_pull top,H.mono e (fun _ h => top_pull h) (marg _ hv)⟩
  returns := by
    intro m d i hi u v hu hv
    apply Set.Infinite.mono _ (H.simultaneous d i hi u v hu hv)
    intro b hb
    have h : H.w d ∈ cyl (fill i b u) := by
      rw [fill_eq]; exact ⟨hu,hb.1⟩
    exact ⟨h,by rw [fill_eq]; exact hb.2⟩

def AnalyticInput : Prop := ∀ P : Set ℕ, PositiveUBD P → Nonempty (Dynamics (liftA P))

theorem question81 (analytic : AnalyticInput) (P : Set ℕ) (h : PositiveUBD P) :
    Answer P := by
  obtain ⟨C⟩ := analytic P h
  exact fromRules (toRules C)

#print axioms fill_eq
#print axioms top_pull
#print axioms toRules
#print axioms bound
#print axioms strip
#print axioms cover
#print axioms beginLive
#print axioms grow
#print axioms addOne
#print axioms sweep
#print axioms advance
#print axioms stepSpec
#print axioms grows
#print axioms escape
#print axioms fusion
#print axioms positiveEscape
#print axioms fromRules
#print axioms question81
end InitialSums
