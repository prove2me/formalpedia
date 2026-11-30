-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.inverse_beta_minus_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:07.863689+00:00
-- url     : https://prove2.me/submissions/71e2b05c-432b-4874-b29b-30eaadf66092

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Theorems.hex_ac.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_betaM_d
import Theorems.hex_59.hex_c4.Thm_Formalism_FourierDecayAlt_P_CutMP_colsV_smono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix InvEig
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : RInvBetaM := by
  intro k r z' w m hz' hw hm M _ _ X
  classical
  have hmem : ∀ t, colsV k r t ∈ jSetR k r := fun t => by
    simp only [jSetR, Finset.mem_filter, Finset.mem_univ, true_and]; exact colsV_smono t
  have e1 : ∀ d ∈ jSetR k r, (∑ t, beM k r z' t * ((m * w).submatrix (colsV k r t) d).det) • X d =
      ∑ t, ((m * w).det * beM k r z' t) • (if d = colsV k r t then X d else 0) := by
    intro d hd
    have hd' : StrictMono d := by simpa [jSetR] using hd
    rw [betaM_d hz' hw hm d hd', Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs <;> simp [mul_assoc]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.smul_sum, Finset.sum_ite_eq', if_pos (hmem t), smul_smul]
end Formalism.FourierDecayAlt.P.CutMP
