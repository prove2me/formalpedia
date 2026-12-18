-- Prove2me | Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
-- name    : SelectiveDisclosure_Belief
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:50.474939+00:00
-- url     : https://prove2.me/theorems/08b1ee72-311c-5325-a97c-f3d55fc41309
-- title:
--   Beliefs Δ(Θ), Bayes-plausible distributions Σ[π₀], commitment payoff V̄(π₀) (equation (1)), optimal experiments, Assumption 2, induced beliefs, σ^θ
-- statement:
--   **Beliefs** are points of the simplex $\Delta(\Theta)\subseteq\mathbb R^\Theta$ (sup-norm distance; $B(\pi,\varepsilon)$ is the open ball). An experiment is identified with the distribution $\sigma$ of the beliefs it induces (p. 8, PDF 9).
--
--   $\Sigma[\pi_0]$: Borel probability measures $\sigma$ on $\Delta(\Theta)$ with mean $\pi_0$, $\int\pi(\theta)\,d\sigma=\pi_0(\theta)$. The **commitment payoff** is $\overline V(\pi_0)=\max_{\sigma\in\Sigma[\pi_0]}\mathbb E_{\pi\sim\sigma}\overline u(\pi)$ (equation (1)); an experiment is **optimal** if it attains it. **Assumption 2**: there is a unique optimal experiment $\sigma^*$. $\sigma$ **induces** $\pi$ if $\sigma[\{\pi\}]>0$; $\Pi^*$ is the set of beliefs induced by $\sigma^*$ and $\Pi^*_\theta$ those with $\theta$ in their support.
--
--   $\sigma^\theta[B]=\int_B\pi(\theta)/\pi_0(\theta)\,d\sigma[\pi]$ (Appendix D, p. 24, PDF 25).
--
--   **Formalization Note.** $\overline V$ is a real `sSup`; the set is nonempty and bounded and the maximum is attained (Carathéodory), so it is the printed max. $\overline u$ and the coordinates are bounded Borel functions, so the integrals are genuine expectations.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Section 3.1, p. 8 (PDF 9), equation (1), Assumption 2; Appendix B, p. 21 (PDF 22); Appendix D, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

open MeasureTheory

namespace SelectiveDisclosure

/-- A belief about the state: a point of the simplex `Δ(Θ) ⊆ ℝ^Θ` (arXiv:2601.05914v1, Section 3.1,
p. 8, PDF 9). It carries the subspace topology, the sup-norm distance and the Borel σ-algebra of
`ℝ^Θ`; `B(π, ε)` of Appendix B is `Metric.ball π ε` for this distance. -/
abbrev Belief (Θ : Type*) [Fintype Θ] := ↥(stdSimplex ℝ Θ)

namespace Environment

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] (E : Environment Θ A)

/-- `σ ∈ Σ[π₀]`: a distribution over beliefs (a Borel probability measure on `Δ(Θ)`) whose mean is
the prior `π₀` (p. 8, PDF 9). The coordinate maps are bounded and continuous, so the integrals are
genuine expectations. -/
def BayesPlausible (σ : ProbabilityMeasure (Belief Θ)) : Prop :=
  ∀ θ, ∫ π, (π : Θ → ℝ) θ ∂(σ : Measure (Belief Θ)) = E.π0 θ

/-- `E_{π∼σ} ū(π)`, the sender's payoff from the distribution of beliefs `σ` when the receiver
breaks ties in the sender's favour. `ū` is bounded and Borel measurable on `Δ(Θ)`, so this is a
genuine expectation. -/
noncomputable def expUBar (σ : ProbabilityMeasure (Belief Θ)) : ℝ :=
  ∫ π, E.uBar (π : Θ → ℝ) ∂(σ : Measure (Belief Θ))

/-- The commitment payoff `V̄(π₀) = max_{σ ∈ Σ[π₀]} Σ_π σ[π] ū(π)` (equation (1), p. 8, PDF 9),
over all Borel probability measures on `Δ(Θ)` with mean `π₀`.

**Formalization Note.** A real `sSup`; the set is nonempty (`δ_{π₀}` is Bayes-plausible) and
bounded by `max uˢ`, and the maximum is attained (Carathéodory), so `sSup` is the paper's `max`. -/
noncomputable def Vbar : ℝ :=
  sSup {v | ∃ σ : ProbabilityMeasure (Belief Θ), E.BayesPlausible σ ∧ E.expUBar σ = v}

/-- An optimal experiment: a Bayes-plausible distribution of beliefs attaining (1) (p. 8, PDF 9). -/
def IsOptimal (σ : ProbabilityMeasure (Belief Θ)) : Prop :=
  E.BayesPlausible σ ∧ E.expUBar σ = E.Vbar

/-- Assumption 2 (p. 8, PDF 9): there is a unique optimal experiment. -/
def Assumption2 : Prop := ∃! σ : ProbabilityMeasure (Belief Θ), E.IsOptimal σ

/-- `σ` is the unique optimal experiment `σ*` of Assumption 2. -/
def IsUniqueOptimal (σ : ProbabilityMeasure (Belief Θ)) : Prop :=
  E.IsOptimal σ ∧ ∀ σ', E.IsOptimal σ' → σ' = σ

/-- `σ^θ[B] = ∫_B π(θ)/π₀(θ) dσ[π]`, the distribution of beliefs conditional on the state `θ`
(Appendix D, p. 24, PDF 25), evaluated at a set `B` of beliefs. The integrand is bounded and
continuous, so this is a genuine integral. -/
noncomputable def condOnState (σ : ProbabilityMeasure (Belief Θ)) (θ : Θ) (B : Set (Belief Θ)) :
    ℝ :=
  ∫ π in B, (π : Θ → ℝ) θ / E.π0 θ ∂(σ : Measure (Belief Θ))

end Environment

/-- The experiment (distribution of beliefs) `σ` induces the belief `π`: `σ[π] > 0` (p. 8, PDF 9).
The beliefs induced by `σ*` form `Π*` (Appendix B); those with `θ` in their support form `Π*_θ`
(p. 11, PDF 12). -/
def Induces {Θ : Type*} [Fintype Θ] (σ : ProbabilityMeasure (Belief Θ)) (π : Belief Θ) : Prop :=
  (σ : Measure (Belief Θ)) {π} ≠ 0

end SelectiveDisclosure


