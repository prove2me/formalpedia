-- Prove2me | solution 1 for GlobalTheory.GaussGauge.polyDeriv_exp_balanced_mul_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:45:23.34965+00:00
-- url     : https://prove2.me/submissions/e6d440c1-edf0-498d-9bee-8a520dd15cab

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_GaussGauge_polyDeriv_exp_mul_dir
import Theorems.hex_8c.hex_5b.Thm_GlobalTheory_GaussGauge_quad_balCoeff
import Theorems.hex_95.hex_e7.Thm_GlobalTheory_GaussGauge_balCoeff_pderiv_eq_zero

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
open GlobalTheory GlobalTheory.GaussGauge
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution {P : Poly ℂ T p q κ} (hP : IsHarmonic P)
    (γ : T → Fin p → Fin q → ℂ) (u : Var T p q κ → W) {B G : W → ℂ} (hBa : AnalyticAt ℂ B 0)
    (hB : ∀ z : Var T p q κ → ℂ, B (∑ i, z i • u i) =
      ∑ t, ∑ a, ∑ b, ∑ k, γ t a b * z (xVar t a k) * z (yVar t b k))
    (hG : AnalyticAt ℂ G 0) :
    polyDeriv P u (fun w => Complex.exp (B w) * G w) 0 = polyDeriv P u G 0 := by
  classical
  exact polyDeriv_exp_mul_dir P _ (balCoeff_pderiv_eq_zero hP γ) u hBa
    (fun z => by rw [hB, quad_balCoeff]) hG
end GlobalTheory.GaussGauge
