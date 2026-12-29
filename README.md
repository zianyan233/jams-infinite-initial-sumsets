# One sequence of infinite sets for all initial sums

[Zenodo DOI](https://doi.org/10.5281/zenodo.25736614)

**Independent preprint · 29 December 2026** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Kra–Moreira–Richter–Robertson, Question 8.1](https://wrap.warwick.ac.uk/id/eprint/178133/1/WRAP-Infinite-sumsets-sets-positive-density-23.pdf#page=46). Affirmative paper proof, including countably infinite abelian groups and positive density of common translates of finite initial rectangles. Lean proves the positive-integer conclusion from explicit local dynamical inputs.

[Kra 等，问题 8.1](https://wrap.warwick.ac.uk/id/eprint/178133/1/WRAP-Infinite-sumsets-sets-positive-density-23.pdf#page=46)。纸面肯定证明，兼及可数无限交换群和有限初段矩形的公共平移正密度。Lean 从显式动力系统输入推出正整数原题结论。

## Verification

Lean 4.36.0, one module, 18 standard-axiom checks. InitialSums.question81 takes AnalyticInput explicitly. The shift construction, ergodic lifting and simultaneous return, general groups and common-translate density are paper-only. Cached untrusted Tectonic build passed.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [JAMS 37 (2024), 637–682 · §8.1, Question 8.1, accepted manuscript p. 45](https://wrap.warwick.ac.uk/id/eprint/178133/1/WRAP-Infinite-sumsets-sets-positive-density-23.pdf#page=46)
- [Journal of the American Mathematical Society · Source article](https://doi.org/10.1090/jams/1030)
- [Kra et al., survey · Conjecture 2.10](https://arxiv.org/pdf/2311.06197#page=6)
- [Li–Su · local cube operations, proofs of Propositions 2.22–2.23](https://arxiv.org/pdf/2610.39637#page=17)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
