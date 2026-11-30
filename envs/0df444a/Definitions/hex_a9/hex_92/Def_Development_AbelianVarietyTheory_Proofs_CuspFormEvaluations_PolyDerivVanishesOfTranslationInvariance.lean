-- Prove2me | Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T19:30:09.297819+00:00
-- url     : https://prove2.me/theorems/a992b428-5aef-4bba-9349-819cbc6e4622
-- title:
--   Poly Deriv Vanishes Of Translation Invariance
-- statement:
--   Definitions and structural lemmas for Poly Deriv Vanishes Of Translation Invariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
namespace GlobalTheory.GaussGauge
section Pairing
variable {σ : Type*} [Fintype σ]
noncomputable def apolar : MvPolynomial σ ℂ →ₗ[ℂ] MvPowerSeries σ ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials σ ℂ).constr ℂ fun m =>
    ((∏ i, (m i).factorial : ℕ) : ℂ) • MvPowerSeries.coeff m
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
end Pairing
section Gauge
variable {σ : Type*} [Fintype σ] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
end Gauge
section Harmonic
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
def balCoeff [DecidableEq T] [DecidableEq κ] (γ : T → Fin p → Fin q → ℂ) :
    Var T p q κ → Var T p q κ → ℂ
  | (t, Sum.inl a, k), (t', Sum.inr b, k') => if t' = t ∧ k' = k then γ t a b else 0
  | _, _ => 0
noncomputable def minorSpan (κ : Type*) [Fintype κ] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) :
    Submodule ℂ (Poly ℂ T p q κ) :=
  Submodule.span ℂ (Set.range fun x : (T → Fin p → κ → ℂ) × (T → Fin q → κ → ℂ) =>
    minorProd c c' x.1 x.2)
variable [DecidableEq T] [DecidableEq κ]
end Harmonic
end GlobalTheory.GaussGauge


