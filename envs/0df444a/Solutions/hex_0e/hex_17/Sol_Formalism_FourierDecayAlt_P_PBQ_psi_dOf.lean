-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.psi_dOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:15:19.40216+00:00
-- url     : https://prove2.me/submissions/50c060dd-9e02-40cd-b725-4afd6fab7f1d

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_2e.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBQ_yA_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_98.hex_b2.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embG_nset
import Theorems.hex_fe.hex_df.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embedded_group_right_action
import Theorems.hex_99.hex_bf.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_inWb_liftVec
import Theorems.hex_0d.hex_38.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_psi_right_action_comm
import Theorems.hex_b6.hex_c3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rn_nset
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_c6.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBG_psi_mul_nset
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_21.hex_14.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_inv
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f6.hex_63.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_nset
import Theorems.hex_27.hex_be.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_inv
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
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
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] NFOne.sg_val
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Bj : B.RealPlaceData k ρ Wp Wq}
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution (hz : inWb k ρ Bj.z) {q : Mt k ρ × Mt k ρ}
    (hq : (Matrix.of q.1 : B.Mat k ρ) ∈ UWset k ρ Bj.z ∧ (Matrix.of q.2 : B.Mat k ρ) ∈ Nset k ρ) (d0 : U.RC k p ρ) :
    psi k (p + ρ) (liftVec k p ρ Bj.z) cStd (U.Rn k p ρ (dOf d0 q)) =
      psi k (p + ρ) (liftVec k p ρ Bj.z) cStd (U.Rn k p ρ d0) := by
  have hsplit : dOf d0 q = LeftFubiniLemmas.rcAct ((Matrix.of q.1 : B.Mat k ρ)⁻¹)
      (LeftFubiniLemmas.rcAct ((Matrix.of q.2 : B.Mat k ρ)⁻¹) d0) := by
    unfold dOf
    rw [yA_eq hq]
    unfold LeftFubiniLemmas.rcAct
    simp only [Matrix.of_apply, Matrix.mul_assoc]
    rfl
  rw [hsplit, LeftFubiniLemmas.psi_right_action_comm k p ρ Bj.z _ _ hz (Formalism.FourierDecayAlt.P.BigCellInversePair.uw_inv hq.1)]
  set ν := (Matrix.of q.2 : B.Mat k ρ) with hν
  have hνi : ν⁻¹ ∈ Nset k ρ := Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_inv hq.2
  have hu : (ν⁻¹)ᴴ * Hpk k ρ * ν⁻¹ = Hpk k ρ := Formalism.QuantumDeterminants.WeylGroupFacts.uh_inv hq.2.1
  have e := LeftFubiniLemmas.embedded_group_right_action k p ρ ν⁻¹ d0 hu
  have hz0 := LeftFubiniLemmas.inWb_liftVec (p := p) hz
  have hE : U.embG k p ρ ν⁻¹ ∈ QuantumDeterminants.Nset k (p + ρ) := LeftFubiniLemmas.embG_nset hνi
  have h1 := congrArg (psi k (p + ρ) (liftVec k p ρ Bj.z) cStd) e
  rw [PBG.psi_mul_nset _ hz0 _ hE (LeftFubiniLemmas.rn_nset d0), PBG.psi_mul_nset _ hz0 _ (LeftFubiniLemmas.rn_nset _) hE] at h1
  have hne : psi k (p + ρ) (liftVec k p ρ Bj.z) cStd (U.embG k p ρ ν⁻¹) ≠ 0 := Complex.exp_ne_zero _
  have := mul_left_cancel₀ hne (h1.trans (mul_comm _ _))
  exact this.symm
end Formalism.FourierDecayAlt.P.PBQ
