-- Prove2me | Definitions.hex_a2.hex_41.Def_DynThreshRD_StaticRD
-- name    : DynThreshRD_StaticRD
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:51.043087+00:00
-- url     : https://prove2.me/theorems/a241c15c-7b1b-58b1-9823-37ab75a23449
-- title:
--   The static sharp regression-discontinuity design: policy value, treatment rate, conditional response functions and the RD estimand (1)
-- statement:
--   One joint law of (Y(0), Y(1), Z) on ℝ³, the same for every cutoff; under π_{c'} the action is A = 1{Z ≥ c'} and Y = Y(A); the policy value V(π_{c'}) = E[Y(1{Z ≥ c'})], the treatment rate E_{π_{c'}}[A] = P(Z ≥ c'); f a density of Z; μ_a a version of z ↦ E[Y(a) | Z = z]; and τ_RD = lim_{z↓c} μ_1(z) - lim_{z↑c} μ_0(z), the discontinuity (1) of z ↦ E[Y | Z = z].
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Section 1.1, pp. 2-3, eq. (1)

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # The static sharp RD design of Section 1.1 (arXiv:2512.15244v2, pp. 2-3, eq. (1))

The joint law `ν` of `(Y(0), Y(1), Z)` is one measure on `ℝ × ℝ × ℝ`, the same for every cutoff
(the distribution is exogenous to the cutoff).  Under the policy `π_{c'}`, `A = 1{Z ≥ c'}` and
`Y = Y(A)`. -/

/-- `Y(a)` on a point `(Y(0), Y(1), Z)`. -/
def potY (a : Bool) (p : ℝ × ℝ × ℝ) : ℝ := if a then p.2.1 else p.1

/-- The running variable `Z`. -/
def runZ (p : ℝ × ℝ × ℝ) : ℝ := p.2.2

/-- The policy value `V(π_{c'}) = E[Y(1{Z ≥ c'})]`. -/
def staticValue (ν : Measure (ℝ × ℝ × ℝ)) (c' : ℝ) : ℝ :=
  ∫ p, potY (decide (c' ≤ runZ p)) p ∂ν

/-- The treatment rate `E_{π_{c'}}[A] = P(Z ≥ c')`. -/
def staticTreatRate (ν : Measure (ℝ × ℝ × ℝ)) (c' : ℝ) : ℝ :=
  ∫ p, (if c' ≤ runZ p then (1 : ℝ) else 0) ∂ν

/-- `f` is a density of `Z` (with respect to Lebesgue measure). -/
def IsZDensity (ν : Measure (ℝ × ℝ × ℝ)) (f : ℝ → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ ν.map runZ = volume.withDensity (fun z => ENNReal.ofReal (f z))

/-- `μ_a` is a version of the conditional response function `z ↦ E[Y(a) | Z = z]`
(`Y(a)` integrable, and `E[Y(a); Z ∈ B] = ∫_B μ_a f` for every Borel `B`). -/
def IsCondResponse (ν : Measure (ℝ × ℝ × ℝ)) (f : ℝ → ℝ) (a : Bool) (μa : ℝ → ℝ) : Prop :=
  Integrable (potY a) ν ∧ ∀ B : Set ℝ, MeasurableSet B →
    ∫ p in runZ ⁻¹' B, potY a p ∂ν = ∫ z in B, μa z * f z

/-- The RD estimand (1): `τ_RD = lim_{z↓c} E[Y | Z = z] - lim_{z↑c} E[Y | Z = z]`, where
`E[Y | Z = z] = μ_1(z)` for `z ≥ c` and `μ_0(z)` for `z < c` (sharp design). -/
def staticTauRD (c : ℝ) (μ0 μ1 : ℝ → ℝ) : ℝ :=
  limUnder (𝓝[>] c) μ1 - limUnder (𝓝[<] c) μ0

end DynThreshRD

end


