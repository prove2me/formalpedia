-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.GG_nabs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:51.119568+00:00
-- url     : https://prove2.me/submissions/38771522-df60-448e-b62f-c93bf44ffa7b

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
import Theorems.hex_11.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_lc
import Theorems.hex_6d.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_fc
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_1b.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc
import Theorems.hex_e6.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx6_lc
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
theorem _root_.solution : d.L.GG * (d.L.nabs * (d.L.ζb * d.L.GGi)) =
    d.L.ζb * d.L.nabs + algebraMap ℂ A d.L.TT * d.L.GGi := by
  have hz : d.L.ζb * d.L.ζ = d.L.GG + algebraMap ℂ A d.L.TT := by
    rw [← fc d (x := d.L.ζ) (by simp) (by simp), d.L.GG_def]; abel
  have h1 : d.L.GG * d.L.ζb = d.L.ζb * d.L.GG := fc d (by simp) (by simp)
  have e : d.L.nabs * (d.L.ζb * d.L.GGi) = d.L.ζb * (d.L.GGi * d.L.nabs) + d.L.ζb * (d.L.ζ * d.L.GGi * d.L.GGi) -
      d.L.GGi := by
    rw [← mul_assoc, d.L.nabs_ζb, sub_mul, one_mul, mul_assoc, d.L.nabs_GGi, mul_add]
  rw [e, mul_sub, mul_add, lc h1, lc h1, ← mul_assoc d.L.GG d.L.GGi, d.L.GG_GGi, one_mul]
  have e2 : d.L.GG * (d.L.ζ * d.L.GGi * d.L.GGi) = d.L.ζ * d.L.GGi := by
    have h3 : d.L.GG * d.L.ζ = d.L.ζ * d.L.GG := fc d (by simp) (by simp)
    simp only [mul_assoc]; rw [lc h3, ← mul_assoc d.L.GG, d.L.GG_GGi, one_mul]
  rw [e2, ← mul_assoc, hz, add_mul, d.L.GG_GGi]
  abel
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
