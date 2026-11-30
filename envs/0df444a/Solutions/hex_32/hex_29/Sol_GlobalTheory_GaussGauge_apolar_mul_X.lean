-- Prove2me | solution 1 for GlobalTheory.GaussGauge.apolar_mul_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:26:07.354158+00:00
-- url     : https://prove2.me/submissions/d8d27163-7137-4062-aefb-b7bc5c60399f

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
    apolar P (MvPowerSeries.X i * F) = apolar (MvPolynomial.pderiv i P) F := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.pderiv_monomial, apolar_monomial, apolar_monomial, MvPowerSeries.X_def,
      MvPowerSeries.coeff_monomial_mul]
    split_ifs with h
    · obtain ⟨m', rfl⟩ := exists_add_of_le h
      rw [add_tsub_cancel_left, add_comm _ m', prod_factorial_add_single]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    · have : m i = 0 := by
        rw [Finsupp.single_le_iff] at h; omega
      simp [this]
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
end GlobalTheory.GaussGauge
