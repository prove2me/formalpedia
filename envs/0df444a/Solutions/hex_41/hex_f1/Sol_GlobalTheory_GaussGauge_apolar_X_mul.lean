-- Prove2me | solution 1 for GlobalTheory.GaussGauge.apolar_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:13:41.760034+00:00
-- url     : https://prove2.me/submissions/cce2f9b4-8d29-43ae-b2fd-d9219f382da4

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_63.hex_58.Thm_GlobalTheory_GaussGauge_apolar_monomial
import Theorems.hex_f6.hex_88.Thm_GlobalTheory_GaussGauge_prod_factorial_add_single
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero



set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
variable {σ : Type*} [Fintype σ]
namespace GlobalTheory.GaussGauge
theorem _root_.solution (i : σ) (P : MvPolynomial σ ℂ) (F : MvPowerSeries σ ℂ) :
    apolar (MvPolynomial.X i * P) F = apolar P (MvPowerSeries.pderiv ℂ i F) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, apolar_monomial, apolar_monomial,
      MvPowerSeries.coeff_pderiv, add_comm _ m, prod_factorial_add_single]
    push_cast
    ring
  | add P Q hP hQ => simp only [mul_add, map_add, LinearMap.add_apply, hP, hQ]
end GlobalTheory.GaussGauge
