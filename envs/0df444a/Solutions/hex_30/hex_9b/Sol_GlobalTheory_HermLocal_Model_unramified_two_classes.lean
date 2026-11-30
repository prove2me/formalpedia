-- Prove2me | solution 1 for GlobalTheory.HermLocal.Model.unramified_two_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:41.300697+00:00
-- url     : https://prove2.me/submissions/96dd4238-c99f-4335-8349-72bf29d8e455

import Mathlib
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsOrthonormalOfUnimodular
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_cb.hex_3c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SumSquaresNeThreeThreeAdic
import Theorems.hex_ef.hex_bd.Thm_GlobalTheory_HermLocal_Model_conjSqrt_apply
import Theorems.hex_7d.hex_16.Thm_GlobalTheory_HermLocal_Model_conjSqrt_ne_one
import Theorems.hex_fd.hex_ca.Thm_GlobalTheory_HermLocal_Model_isQuadratic
import Theorems.hex_07.hex_96.Thm_GlobalTheory_HermLocal_Model_three_not_sum
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_a1.hex_cb.Thm_GlobalTheory_Published_hermitianLocalGlobal_holds
import Theorems.hex_78.hex_d3.Thm_GlobalTheory_SplitWeil_Model_padic_localField
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HermLocal
open GlobalTheory GlobalTheory.HermLocal GlobalTheory.HermLocal.Model
namespace GlobalTheory.HermLocal.Model
theorem _root_.solution : ¬ ∃ P : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ_[3] (-1) 0),
    P.det ≠ 0 ∧ !![1, 0; 0, 1] = Pᵀ * !![1, 0; 0, 3] * P.map (conjSqrt (-1)) := by
  haveI := GlobalTheory.SplitWeil.Model.padic_localField 3
  haveI := isQuadratic (-1 : ℚ_[3])
  haveI : CharZero (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[3] _).injective
  rw [GlobalTheory.Published.hermitianLocalGlobal_holds.1 ℚ_[3] two_ne_zero _ (conjSqrt (-1))
    (conjSqrt_ne_one (-1) two_ne_zero) 2 _ _ ?_ ?_ ?_ ?_]
  · rintro ⟨x, hx⟩
    have h3 : (3 : QuadraticAlgebra ℚ_[3] (-1) 0) = x * star x := by
      simpa [Matrix.det_fin_two, conjSqrt_apply] using hx
    have := congrArg QuadraticAlgebra.re h3
    have h4 : (3 : QuadraticAlgebra ℚ_[3] (-1) 0).re = 3 := by
      exact_mod_cast QuadraticAlgebra.re_natCast (R := ℚ_[3]) (a := -1) (b := 0) 3
    rw [h4] at this
    simp at this
    exact three_not_sum x.re x.im (by rw [this]; ring)
  · intro a b; fin_cases a <;> fin_cases b <;> simp [map_ofNat]
  · intro a b; fin_cases a <;> fin_cases b <;> simp
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
end GlobalTheory.HermLocal.Model
