-- Prove2me | Definitions.hex_38.hex_5e.Def_PersuadeLearn_Blackwell
-- name    : PersuadeLearn_Blackwell
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:26.35614+00:00
-- url     : https://prove2.me/theorems/385eb4c1-d516-5f60-ab0f-7574f5613196
-- title:
--   Blackwell order $\preceq_B$ on positive finite measures (§2.3)
-- statement:
--   $\mu\preceq_B\nu$ iff $\nu=\kappa\circ\mu$ for some probability (mean-preserving Markov) kernel $\kappa$. For probability measures this is the paper's Blackwell order (it forces equal means); for positive finite measures it is the paper's extension $|\mu|=|\nu|$ and $\mu/|\mu|\preceq_B\nu/|\nu|$, the zero measure being related only to itself.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 2.3, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- The Blackwell order `μ ⪯_B ν` (arXiv:2407.13964v1, Section 2.3, p. 10 (PDF 10)):
`ν` is a mean-preserving spread of `μ`, i.e. `ν = κ ∘ μ` for some probability kernel `κ`.

**Formalization Note.** The paper defines `⪯_B` for probability measures with equal means
("equivalently, if there exists a probability kernel `σ` such that `σ ∘ μ = ν`") and extends
it to positive finite measures by `|μ| = |ν|` and `μ/|μ| ⪯_B ν/|ν|`. The single kernel
formulation used here covers both: a mean-preserving Markov kernel preserves total mass and
first moment, `(c μ).bind κ = c (μ.bind κ)`, and the zero measure is related only to itself.
So for positive finite measures it is the paper's relation, and for probability measures it is
the paper's Blackwell order (the equal-mean requirement is implied). -/
def BlackwellLE (μ ν : Measure Belief) : Prop :=
  ∃ κ : Kernel Belief Belief, IsProbKernel κ ∧ μ.bind κ = ν

end PersuadeLearn


