-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.omBlock_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:05:27.430505+00:00
-- url     : https://prove2.me/submissions/d36c38c6-ba17-41c2-b913-9e081edd7064

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_cf.hex_f8.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_hMat_rev
import Theorems.hex_06.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_lowW_of_empty
import Theorems.hex_1e.hex_05.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_probE
import Theorems.hex_d5.hex_67.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_isProbabilityMeasure_rank_one_torus
import Theorems.hex_23.hex_09.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_character_rank_one_eq_one
import Theorems.hex_8f.hex_dd.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_corner_matrix_rank_one_eq
import Theorems.hex_95.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_chars_block
import Theorems.hex_29.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_mat_block
import Theorems.hex_a9.hex_e3.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_eD_apply
import Theorems.hex_17.hex_b3.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_eD_mp
import Theorems.hex_48.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_muBlock_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_5e.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_dropE_mp
import Theorems.hex_da.hex_49.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_psiH_split
import Theorems.hex_be.hex_c7.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_subS_one
import Theorems.hex_bf.hex_ad.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_xiE_apply
import Theorems.hex_93.hex_32.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_xiE_mp
import Theorems.hex_d9.hex_48.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_zj_split
import Theorems.hex_94.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_zj_zero
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_04.hex_a7.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_psiH_split
import Theorems.hex_45.hex_40.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_sfXiH
import Theorems.hex_39.hex_30.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_xiE_apply
import Theorems.hex_b5.hex_f3.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_xiE_mp
import Theorems.hex_2c.hex_fb.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_zj_split
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution (β : ℂ) (n : ℕ) (t c : ℂ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Φ : G.Mat (n + 1) → V) :
    G.OmBlock β n Φ t c = (((Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ (Fintype.card (Fin n) +
        (Fintype.card (G.UT n) + Fintype.card (Fin n))) : NNReal) : ℝ) : ℂ) •
      U.PhiTop (p := n + 1) (s := 0) β (σB n) (Fub.dQ (fun _ : Fin n => t) (fun _ : Fin 1 => c)) Φ
        (fun x => x.elim0) := by
  set σh : Equiv.Perm (Fin n) := Fin.revPerm
  set σb : Equiv.Perm (Fin 1) := 1

  let gA : U.XiH n 1 σh × U.XiH 1 0 σb → V := fun y =>
    U.psiH β σb y.2 • (U.psiH β σh y.1 • Φ (U.ZjH (p := n) (s := 1) σh (fun _ => t) y.1
      (U.ZjH (p := 1) (s := 0) σb (fun _ => c) y.2 (fun x => x.elim0))))
  have hA : (fun η : U.XiH (n + 1) 0 (σB n) => U.psiH β (σB n) η •
      Φ (U.ZjH (p := n + 1) (s := 0) (σB n) (Fub.dQ (fun _ : Fin n => t) (fun _ : Fin 1 => c)) η
        (fun x => x.elim0))) = gA ∘ Fub.xiE σh σb := by
    funext η
    obtain ⟨⟨a0, b0⟩, v, u⟩ := η
    rw [Function.comp_apply, Fub.xiE_apply]
    simp only [gA, U.ZjH, Dx2.SL.zj_zero]
    rw [Fub.zj_split σh σb (fun _ => t) (fun _ => c) v u,
      Fub.psiH_split σh σb β a0 b0 (Dx2.SL.uniqueT 1).toInhabited.default v u, mul_comm]
    exact (smul_smul _ _ _).symm
  have s1 := Fub.sfXiH n 1 σh
  have hP1 : U.PhiTop (p := n + 1) (s := 0) β (σB n) (Fub.dQ (fun _ : Fin n => t) (fun _ : Fin 1 => c)) Φ
      (fun x => x.elim0) = ∫ y, gA y ∂(volume.prod volume) := by
    unfold U.PhiTop
    rw [show U.muXiH (n + 1) 0 (σB n) = volume from rfl, hA]
    exact (Fub.xiE_mp σh σb).integral_comp' gA

  let eB : U.XiH n 1 σh × U.XiH 1 0 σb ≃ᵐ U.XiH n 1 σh :=
    MeasurableEquiv.prodComm.trans (Dx2.SL.dropE (U.XiH 1 0 σb) (U.XiH n 1 σh))
  have hT1 := isProbabilityMeasure_rank_one_torus
  have heB : MeasurePreserving eB (volume.prod volume) volume :=
    (Dx2.SL.dropE_mp (U.XiH 1 0 σb) (U.XiH n 1 σh) volume volume).comp Measure.measurePreserving_swap
  let gB : U.XiH n 1 σh → V := fun x =>
    U.psiH β σh x • Φ (U.ZjH (p := n) (s := 1) σh (fun _ => t) x (Matrix.of fun _ _ => c))
  have hB : gA = gB ∘ eB := by
    funext y
    obtain ⟨x, y2⟩ := y
    simp only [gA, gB, Function.comp_apply]
    rw [character_rank_one_eq_one, one_smul, corner_matrix_rank_one_eq]
    rfl
  have hP2 : ∫ y, gA y ∂(volume.prod volume) = ∫ x, gB x := by
    rw [hB]; exact heB.integral_comp' gB

  let eC : U.XiH n 1 σh ≃ᵐ ((Fin 1 → Fin n → ℂ) × (Fin n → Fin 1 → ℂ)) × (G.UT n → ℂ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (Dx2.SL.dropE (U.LW σh → ℂ) (G.UT n → ℂ))
  have hL : IsProbabilityMeasure (volume : Measure (U.LW σh → ℂ)) := probE
  have s2 : SigmaFinite (volume : Measure (G.UT n → ℂ)) := inferInstance
  have s2' : SigmaFinite (volume : Measure (U.LW σh → ℂ)) := inferInstance
  have s3 : SFinite (volume : Measure ((U.LW σh → ℂ) × (G.UT n → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have s4a : SigmaFinite (volume : Measure (Fin 1 → Fin n → ℂ)) := inferInstance
  have s4b : SigmaFinite (volume : Measure (Fin n → Fin 1 → ℂ)) := inferInstance
  have s4 : SFinite (volume : Measure ((Fin 1 → Fin n → ℂ) × (Fin n → Fin 1 → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have heC : MeasurePreserving eC volume volume :=
    (MeasurePreserving.id _).prod (Dx2.SL.dropE_mp (U.LW σh → ℂ) (G.UT n → ℂ) volume volume)
  let gC : ((Fin 1 → Fin n → ℂ) × (Fin n → Fin 1 → ℂ)) × (G.UT n → ℂ) → V := fun q =>
    G.psi β (U.supS (G.upper q.2) + U.cornerA q.1.1 + U.cornerB q.1.2) •
      Φ (U.Zj q.1.1 q.1.2 (G.ptLong n t * G.upper q.2) (Matrix.of fun _ _ => c))
  have hC : gB = gC ∘ eC := by
    funext x
    obtain ⟨⟨a, b⟩, v, u⟩ := x
    simp only [gB, gC, Function.comp_apply]
    have e1 : U.headH σh (fun _ => t) v u = G.ptLong n t * G.upper u := by
      unfold U.headH
      rw [lowW_of_empty, Matrix.mul_one, ← hMat_rev]
      rfl
    unfold U.psiH U.ZjH
    rw [lowW_of_empty, Matrix.mul_one, Matrix.mul_nonsing_inv _ (Dx2.SL.isUnit_wP σh), Dx2.SL.subS_one, zero_add,
      e1]
    rfl
  have hP3 : ∫ x, gB x = ∫ q, gC q := by
    rw [hC]; exact heC.integral_comp' gC

  have hD : gC = G.blockIntegrand β n Φ t c ∘ eD n := by
    funext q
    obtain ⟨⟨a, b⟩, u⟩ := q
    simp only [gC, Function.comp_apply, eD_apply, G.blockIntegrand]
    rw [chars_block, mat_block]
  have hP4 : ∫ q, gC q = ∫ q, G.blockIntegrand β n Φ t c q ∂(volume.prod (volume.prod volume)) := by
    rw [hD]; exact (eD_mp n).integral_comp' _
  rw [hP1, hP2, hP3, hP4]
  unfold G.OmBlock
  rw [muBlock_eq, integral_smul_nnreal_measure, NNReal.smul_def, ← Complex.coe_smul]
end Formalism.FourierDecayAlt.P.PBJ.Om
