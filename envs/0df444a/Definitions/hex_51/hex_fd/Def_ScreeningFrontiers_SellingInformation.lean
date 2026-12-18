-- Prove2me | Definitions.hex_51.hex_fd.Def_ScreeningFrontiers_SellingInformation
-- name    : ScreeningFrontiers_SellingInformation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:06.448+00:00
-- url     : https://prove2.me/theorems/51fdcb56-7979-516c-98ce-3c9780076fcc
-- title:
--   Selling information: experiments, truth-or-noise, Arrow–Pratt comparisons (§5.4)
-- statement:
--   Finite $\Omega$, uniform prior $\mu_0$; experiments are Bayes-plausible distributions $\gamma$ of posteriors; $v(\gamma,t)=\int u(\mu,t)d\gamma-u(\mu_0,t)$. Truth-or-noise $\gamma_\alpha=\sum_\omega\mu_0(\omega)\delta_{(1-\alpha)\mu_0+\alpha\delta_\omega}$; full information $\gamma_1$; no information $\delta_{\mu_0}$. Symmetric setting: $u(\cdot,t)$ convex, $u(\mu_0,t)=0$, permutation-invariant, strictly increasing in $t$ for $\mu\ne\mu_0$, regular. Increasingly concave / strictly increasingly convex: $u(\cdot,t')=g\circ u(\cdot,t)$ with $g$ nondecreasing and concave / strictly convex on the range of $u(\cdot,t)$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 5.4, pp. 38–39

import Mathlib

open MeasureTheory Set

namespace ScreeningFrontiers

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The uniform prior `µ₀` on the finite state space `Ω` (arXiv:2602.20087v2, Section 5.4, p. 38);
beliefs are probability vectors `µ : Ω → ℝ` in `stdSimplex ℝ Ω`. -/
noncomputable def uniformPrior : Ω → ℝ := fun _ => 1 / (Fintype.card Ω : ℝ)

/-- An experiment, identified with a Bayes-plausible distribution of posteriors
(arXiv:2602.20087v2, p. 38): a probability measure `γ` on beliefs with `∫ µ dγ(µ) = µ₀`. -/
def IsExperiment (γ : Measure (Ω → ℝ)) : Prop :=
  IsProbabilityMeasure γ ∧ γ (stdSimplex ℝ Ω)ᶜ = 0 ∧ ∀ ω, ∫ ν, ν ω ∂γ = uniformPrior ω

/-- The allocation space `X` of Proposition 8: all Bayes-plausible posterior distributions. -/
def experiments : Set (Measure (Ω → ℝ)) := {γ | IsExperiment γ}

/-- A type-`t` buyer's value for the experiment `γ`: `v(γ,t) = ∫ u(µ,t) dγ(µ) − u(µ₀,t)`
(p. 38); with the normalization `u(µ₀,t) = 0` this is `∫ u(µ,t) dγ(µ)`. -/
noncomputable def infoValue (u : (Ω → ℝ) → ℝ → ℝ) (γ : Measure (Ω → ℝ)) (t : ℝ) : ℝ :=
  ∫ ν, u ν t ∂γ - u uniformPrior t

/-- The belief `µ^ω_α := (1 − α)µ₀ + αδ_ω` (p. 38). -/
noncomputable def truthOrNoiseBelief (α : ℝ) (ω : Ω) : Ω → ℝ :=
  (1 - α) • (uniformPrior : Ω → ℝ) + α • Pi.single ω 1

/-- The truth-or-noise experiment `γ_α := ∑_ω µ₀(ω) δ_{µ^ω_α}` (p. 38). -/
noncomputable def truthOrNoise (α : ℝ) : Measure (Ω → ℝ) :=
  ∑ ω, ENNReal.ofReal (uniformPrior ω) • Measure.dirac (truthOrNoiseBelief α ω)

/-- Full information `γ⋆ = γ₁ = ∑_ω µ₀(ω) δ_{δ_ω}`. -/
noncomputable def fullInformation : Measure (Ω → ℝ) := truthOrNoise 1

/-- No information `γ₀ = δ_{µ₀}`; its value is `0`, so it is the outside option `∅`. -/
noncomputable def noInformation : Measure (Ω → ℝ) := Measure.dirac uniformPrior

/-- The standing assumptions of the selling-information application (arXiv:2602.20087v2,
pp. 38–39) on the indirect utility `u(µ,t)`: for each type, `u(·,t)` is convex on beliefs and
normalized by `u(µ₀,t) = 0`; the environment is symmetric (`u` is invariant under permutations of
the states); types are vertically ordered (`u(µ,·)` is strictly increasing for `µ ≠ µ₀`); and the
main model's regularity on beliefs × types (`u` continuous, differentiable in `t` with continuous
derivative). -/
def IsSymmetricInfoSetting (tl th : ℝ) (u : (Ω → ℝ) → ℝ → ℝ) : Prop :=
  tl < th ∧
    (∀ t ∈ Icc tl th, ConvexOn ℝ (stdSimplex ℝ Ω) (fun ν => u ν t)) ∧
    (∀ t, u uniformPrior t = 0) ∧
    (∀ σ : Equiv.Perm Ω, ∀ ν ∈ stdSimplex ℝ Ω, ∀ t ∈ Icc tl th, u (ν ∘ σ) t = u ν t) ∧
    (∀ ν ∈ stdSimplex ℝ Ω, ν ≠ uniformPrior → StrictMonoOn (u ν) (Icc tl th)) ∧
    ContinuousOn (fun z : (Ω → ℝ) × ℝ => u z.1 z.2) (stdSimplex ℝ Ω ×ˢ Icc tl th) ∧
    ∃ ut : (Ω → ℝ) → ℝ → ℝ,
      ContinuousOn (fun z : (Ω → ℝ) × ℝ => ut z.1 z.2) (stdSimplex ℝ Ω ×ˢ Icc tl th) ∧
      ∀ ν ∈ stdSimplex ℝ Ω, ∀ t ∈ Icc tl th, HasDerivWithinAt (u ν) (ut ν t) (Icc tl th) t

/-- `u(·,t)` is increasingly concave in `t` (p. 39): for `t < t'` there is a nondecreasing concave
`g` with `u(·,t') = g ∘ u(·,t)` on beliefs (`g` is defined on the interval of values of
`u(·,t)`). -/
def IncreasinglyConcave (tl th : ℝ) (u : (Ω → ℝ) → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' → ∃ g : ℝ → ℝ,
    MonotoneOn g ((fun ν => u ν t) '' stdSimplex ℝ Ω) ∧
      ConcaveOn ℝ ((fun ν => u ν t) '' stdSimplex ℝ Ω) g ∧
      ∀ ν ∈ stdSimplex ℝ Ω, u ν t' = g (u ν t)

/-- `u(·,t)` is strictly increasingly convex in `t` (p. 39): as above with `g` nondecreasing and
strictly convex. -/
def StrictlyIncreasinglyConvex (tl th : ℝ) (u : (Ω → ℝ) → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' → ∃ g : ℝ → ℝ,
    MonotoneOn g ((fun ν => u ν t) '' stdSimplex ℝ Ω) ∧
      StrictConvexOn ℝ ((fun ν => u ν t) '' stdSimplex ℝ Ω) g ∧
      ∀ ν ∈ stdSimplex ℝ Ω, u ν t' = g (u ν t)

end ScreeningFrontiers


