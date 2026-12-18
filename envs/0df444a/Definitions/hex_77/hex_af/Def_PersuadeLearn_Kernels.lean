-- Prove2me | Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels
-- name    : PersuadeLearn_Kernels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:46.475094+00:00
-- url     : https://prove2.me/theorems/77afc464-341a-5c66-b80a-a27a106dfccd
-- title:
--   Beliefs, mass and mean of a positive measure, the incentive constraint, probability kernels, support (§2.2)
-- statement:
--   Beliefs are points of $[0,1]$ (Mathlib's `unitInterval`). For a positive finite measure $\nu$ on $[0,1]$: its mass $|\nu|=\nu([0,1])$, its first moment $\int x\,d\nu$ and its mean $\bar\nu=\frac1{|\nu|}\int x\,d\nu$. The incentive constraint $\bar\nu\ge l$ on a stopped measure is written $\int x\,d\nu\ge l|\nu|$ (so the zero measure satisfies it). A *probability kernel* is a Markov kernel $\sigma:[0,1]\to\Delta([0,1])$ with $\int y\,d\sigma(x)(y)=x$ for every $x$; the pushforward $\sigma\circ\mu(B)=\int\sigma(x)(B)\,d\mu(x)$ is `μ.bind σ`. The support of a measure is its closed support (points all of whose open neighbourhoods have positive measure).
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 2.2, pp. 8–9 (PDF 8–9)

import Mathlib

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- The belief space `[0, 1]` (Arieli, Babichenko, Shaiderman, Shi, *Persuading while Learning*,
arXiv:2407.13964v1, Section 2, p. 5 (PDF 5)): a point `x` is the probability assigned to the
state `ω = 1`. It is Mathlib's `unitInterval` with its Borel σ-algebra. -/
abbrev Belief : Type := unitInterval

/-- The total mass `|ν| = ν([0, 1])` of a positive measure on `[0, 1]` (arXiv:2407.13964v1,
Section 2.2, p. 9 (PDF 9)).

**Formalization Note.** Every measure to which this is applied is finite. -/
noncomputable def mass (ν : Measure Belief) : ℝ := ν.real Set.univ

/-- The first moment `∫ x dν(x)` of a positive measure on `[0, 1]`. The paper's mean
`ν̄ = (1/|ν|) ∫ x dν(x)` (arXiv:2407.13964v1, p. 9 (PDF 9)) is `firstMoment ν / mass ν`. -/
noncomputable def firstMoment (ν : Measure Belief) : ℝ := ∫ x, (x : ℝ) ∂ν

/-- The paper's mean `ν̄ = (1/|ν|) ∫ x dν(x)` of a positive finite measure (arXiv:2407.13964v1,
p. 9 (PDF 9)); it is only used for `|ν| > 0`. -/
noncomputable def meanOf (ν : Measure Belief) : ℝ := firstMoment ν / mass ν

/-- The incentive constraint `ν̄ ≥ l` on a stopped (eliminated) measure (arXiv:2407.13964v1,
constraint (1), p. 7, and Lemma 1, p. 9 (PDF 7, 9)), written multiplicatively:
`∫ x dν ≥ l |ν|`.

**Formalization Note.** For `|ν| > 0` this is exactly `ν̄ ≥ l`; for `ν = 0` (a period in which the
sender stops with probability zero) it holds, which is how the paper treats such periods
(Appendix C, p. 38: "either `ν_t` is the zero measure or `ν̄_t = l`"). -/
def IsIC (l : ℝ) (ν : Measure Belief) : Prop := l * mass ν ≤ firstMoment ν

/-- A probability kernel in the sense of the paper (arXiv:2407.13964v1, Section 2.2, p. 8
(PDF 8)): a measurable map `σ : [0, 1] → Δ([0, 1])` with `E_{X ∼ σ(x)}[X] = x` for every
`x ∈ [0, 1]`, i.e. a mean-preserving Markov kernel. The pushforward `σ ∘ μ` of the paper is
`μ.bind σ`. -/
def IsProbKernel (σ : Kernel Belief Belief) : Prop :=
  IsMarkovKernel σ ∧ ∀ x : Belief, ∫ y, (y : ℝ) ∂(σ x) = x

/-- The (closed) support of a measure on `[0, 1]`: the points all of whose open neighbourhoods
have positive measure. This is the "support of `X_t`" of Lemma 2 (arXiv:2407.13964v1, p. 11
(PDF 11)) when applied to the law of `X_t`. -/
def measSupport (μ : Measure Belief) : Set Belief :=
  {x | ∀ U : Set Belief, IsOpen U → x ∈ U → 0 < μ U}

end PersuadeLearn


