-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RvB.alJ_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:03.481567+00:00
-- url     : https://prove2.me/submissions/ed103879-29ac-4090-a7f0-936d54101617

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_ec.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_row_e
import Theorems.hex_b6.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_herm_wCell_last_mul_mulVec_eq_of_inWb
import Theorems.hex_08.hex_f3.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RvB_det_updateRow_sum__81ec07121cb3
import Theorems.hex_b4.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_arow_update
import Theorems.hex_c0.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_yrow_sum
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}
variable {c : Fin r → ℂ} {g : Q.Mx k r}
namespace Formalism.FourierDecayAlt.P.CutMP.RvB
theorem _root_.solution (hc : c ∈ OmX r) (hg : g ∈ Q.Glev k r (Fin.last r)) {z : Fin (2 * r + k + 1) → ℂ}
    (hz : inWb k r z) (J : Fin (r + k) → Fin (2 * r + k + 1)) :
    alJ k r z (Q.wCell k r (Fin.last r) c * g) J =
      ∑ t : Fin (k + 1), herm (Hpk k r) (g *ᵥ bvec (wI k r t)) z * (Arow c J t).det := by
  have hM : (Matrix.of fun p q => rowV k r z (Q.wCell k r (Fin.last r) c * g) J p q) =
      (Arow c J ⟨0, by omega⟩).updateRow ⟨r, by omega⟩
        (∑ t : Fin (k + 1), herm (Hpk k r) (g *ᵥ bvec (wI k r t)) z • bvec (wI k r t)) := by
    rw [← yrow_sum hg hz]
    ext p q
    rw [Matrix.updateRow_apply]
    by_cases hp : p = (⟨r, by omega⟩ : Fin (2 * r + k + 1))
    · rw [if_pos hp]
      subst hp
      simp only [Matrix.of_apply, rowV, dif_neg (lt_irrefl r)]
      rw [dif_pos trivial]
      exact herm_wCell_last_mul_mulVec_eq_of_inWb hc hz (bvec q)
    · rw [if_neg hp]
      have hp' : p.val ≠ r := fun h => hp (Fin.ext h)
      simp only [Matrix.of_apply, rowV, Arow]
      by_cases h1 : p.val < r
      · rw [dif_pos h1, dif_pos h1, row_e hc hg]
      · rw [dif_neg h1, dif_neg h1, dif_neg hp', dif_neg hp']
  unfold alJ
  rw [hM, det_updateRow_sum' _ _ Finset.univ]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [arow_update]
end Formalism.FourierDecayAlt.P.CutMP.RvB
