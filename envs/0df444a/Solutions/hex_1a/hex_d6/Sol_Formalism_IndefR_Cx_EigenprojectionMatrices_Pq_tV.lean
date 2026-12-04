-- Prove2me | solution 1 for Formalism.IndefR.Cx.EigenprojectionMatrices.Pq_tV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:47:29.876265+00:00
-- url     : https://prove2.me/submissions/e18c7eab-f005-47f1-9389-9ad1493dd1dd

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Theorems.hex_d4.hex_84.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_tV_adj
import Theorems.hex_5c.hex_55.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_tV_zE
import Theorems.hex_c1.hex_fe.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_HZ_unit
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4f.hex_1a.Thm_Formalism_L2_DIV_BlockDat_Pq_orth
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} {Z : Submodule K B.S.Forms}
namespace Formalism.IndefR.Cx.EigenprojectionMatrices
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (hH : B.OkH) (hZ : ∀ i, Z ≤ Z.comap (B.op i)) (i : B.Pl × ℕ) :
    B.Pq ℓ Z * tV B ℓ i = (B.Pq ℓ Z * tV B ℓ i * B.zE ℓ Z) * B.Pq ℓ Z := by
  obtain ⟨hPE, hEH⟩ := (BlockDat.Pq_orth h.conj h.ok h.irr : IsOrthProj (B.HV ℓ) (B.zE ℓ Z) (B.Pq ℓ Z))
  obtain ⟨i', hi'⟩ := tV_adj h hH i
  have hX := tV_zE h hZ i'
  have hW : IsUnit ((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z) := HZ_unit h
  have key : (B.zE ℓ Z)ᴴ * B.HV ℓ * tV B ℓ i * (1 - B.zE ℓ Z * B.Pq ℓ Z) = 0 := by
    calc (B.zE ℓ Z)ᴴ * B.HV ℓ * tV B ℓ i * (1 - B.zE ℓ Z * B.Pq ℓ Z)
        = (B.zE ℓ Z)ᴴ * (B.HV ℓ * tV B ℓ i) * (1 - B.zE ℓ Z * B.Pq ℓ Z) := by
          simp only [Matrix.mul_assoc]
      _ = (B.zE ℓ Z)ᴴ * ((tV B ℓ i')ᴴ * B.HV ℓ) * (1 - B.zE ℓ Z * B.Pq ℓ Z) := by rw [hi']
      _ = (tV B ℓ i' * B.zE ℓ Z)ᴴ * B.HV ℓ * (1 - B.zE ℓ Z * B.Pq ℓ Z) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (B.zE ℓ Z * (B.Pq ℓ Z * tV B ℓ i' * B.zE ℓ Z))ᴴ * B.HV ℓ * (1 - B.zE ℓ Z * B.Pq ℓ Z) := by
          rw [hX]
      _ = (B.Pq ℓ Z * tV B ℓ i' * B.zE ℓ Z)ᴴ * ((B.zE ℓ Z)ᴴ * B.HV ℓ * (1 - B.zE ℓ Z * B.Pq ℓ Z)) := by
          rw [Matrix.conjTranspose_mul (B.zE ℓ Z)]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hEH, Matrix.mul_zero]
  have hWP : (B.zE ℓ Z)ᴴ * B.HV ℓ = ((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z) * B.Pq ℓ Z := by
    have e := hEH
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at e
    exact e.trans (Matrix.mul_assoc _ _ _).symm
  have hdet : IsUnit ((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hP : ((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z)⁻¹ * ((B.zE ℓ Z)ᴴ * B.HV ℓ) = B.Pq ℓ Z := by
    have e := congrArg (fun M => ((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z)⁻¹ * M) hWP
    rw [e, ← Matrix.mul_assoc ((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z)⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have h3 : B.Pq ℓ Z * tV B ℓ i * (1 - B.zE ℓ Z * B.Pq ℓ Z) = 0 := by
    calc B.Pq ℓ Z * tV B ℓ i * (1 - B.zE ℓ Z * B.Pq ℓ Z)
        = ((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z)⁻¹ * ((B.zE ℓ Z)ᴴ * B.HV ℓ) * tV B ℓ i *
          (1 - B.zE ℓ Z * B.Pq ℓ Z) := by rw [hP]
      _ = ((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z)⁻¹ *
          ((B.zE ℓ Z)ᴴ * B.HV ℓ * tV B ℓ i * (1 - B.zE ℓ Z * B.Pq ℓ Z)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [key, Matrix.mul_zero]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h3
  exact h3.trans (by simp only [Matrix.mul_assoc])
end Formalism.IndefR.Cx.EigenprojectionMatrices
