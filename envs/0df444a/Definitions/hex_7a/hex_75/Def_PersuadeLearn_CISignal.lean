-- Prove2me | Definitions.hex_7a.hex_75.Def_PersuadeLearn_CISignal
-- name    : PersuadeLearn_CISignal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:22.680918+00:00
-- url     : https://prove2.me/theorems/7a756611-536c-53ee-b10c-5610c6ff1d3e
-- title:
--   Kernels of conditionally independent signals (§2.4)
-- statement:
--   For a measurable signal space $S$ and a probability kernel $G:\{0,1\}\to\Delta(S)$, the prior $y$ and $G$ give $P_y$; the posterior is $p_y(s)=y\,\frac{dG(1)}{d(yG(1)+(1-y)G(0))}(s)$ and $\sigma_y$ is the law of $p_y(s)$. A kernel represents a conditionally independent signal if $\sigma(y)=\sigma_y$ for all $y$ for some such $S,G$. (The printed codomain $\Delta(\{0,1\})$ is a typo for $\Delta([0,1])$.)
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 2.4, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- The posterior law of a conditionally independent signal (arXiv:2407.13964v1, Section 2.4,
p. 11 (PDF 11)). A signal space `S` and a kernel `G : {0, 1} → Δ(S)` (here `Bool → Δ(S)`,
`true` for `ω = 1`) together with a prior `y ∈ [0, 1]` generate `P_y ∈ Δ(Ω × S)`; the posterior
is `p_y(s) = P_y(ω = 1 | s) = y · dG(1)/d(y G(1) + (1 − y) G(0)) (s)` and `σ_y` is the law of
`p_y(s)` under `P_y`, whose `S`-marginal is `m_y = y G(1) + (1 − y) G(0)`.

**Formalization Note.** `p_y` is computed with Mathlib's Radon–Nikodym derivative, a measurable
version; it lies in `[0, 1]` `m_y`-a.e., and the projection onto `[0, 1]` only changes it on an
`m_y`-null set, so the law is unaffected. -/
noncomputable def ciPosteriorLaw {S : Type} [MeasurableSpace S] (G : Kernel Bool S)
    (y : Belief) : Measure Belief :=
  let m : Measure S := ENNReal.ofReal (y : ℝ) • G true + ENNReal.ofReal (1 - (y : ℝ)) • G false
  m.map (fun s => Set.projIcc (0 : ℝ) 1 zero_le_one ((y : ℝ) * ((G true).rnDeriv m s).toReal))

/-- A kernel represents a conditionally independent signal (arXiv:2407.13964v1, Section 2.4 and
Lemma 3, p. 11 (PDF 11)): `σ : y ↦ σ_y` for some measurable signal space `S` and some probability
kernel `G : {0, 1} → Δ(S)`. (The printed codomain `Δ({0, 1})` of `σ` is a typo for
`Δ([0, 1])`.) -/
def RepresentsCISignal (σ : Kernel Belief Belief) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (G : Kernel Bool S), IsMarkovKernel G ∧
    ∀ y : Belief, σ y = ciPosteriorLaw G y

end PersuadeLearn


