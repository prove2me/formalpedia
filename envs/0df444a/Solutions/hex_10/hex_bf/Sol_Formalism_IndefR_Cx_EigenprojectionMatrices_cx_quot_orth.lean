-- Prove2me | solution 1 for Formalism.IndefR.Cx.EigenprojectionMatrices.cx_quot_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:46.64736+00:00
-- url     : https://prove2.me/submissions/929293e6-6f5d-42e7-873e-cb2b05d9aa35

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Theorems.hex_f7.hex_17.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_linF_commute
import Theorems.hex_d1.hex_26.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_cx_eig_orth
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
import Theorems.hex_29.hex_91.Thm_Formalism_L2_Col_eigSum_le_comap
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
variable {n d : ℕ} {I : Type} (N : I → Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
namespace Formalism.IndefR.Cx.EigenprojectionMatrices
theorem _root_.solution (hA : A.PosDef) (adj : ∀ i, ∃ i', A * N i = (N i')ᴴ * A) (P : Matrix (Fin d) (Fin n) ℂ)
    (M : I → Matrix (Fin d) (Fin d) ℂ) (hPN : ∀ i, P * N i = M i * P) (hR : IsUnit (P * A⁻¹ * Pᴴ).det)
    (hc : Col.PairComm (linF N)) (hs : Col.SplitOver (linF N)) {C C' : (I → ℂ) → Prop} (hCC : ∀ y, C' y → ¬ C y)
    {u u' : Fin n → ℂ} (hu : u ∈ Col.eigSum (linF N) C) (hu' : u' ∈ Col.eigSum (linF N) C') :
    star (P *ᵥ u) ⬝ᵥ (P * A⁻¹ * Pᴴ)⁻¹ *ᵥ (P *ᵥ u') = 0 := by
  have hdA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdA
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdA
  generalize hRdef : P * A⁻¹ * Pᴴ = R at hR ⊢
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR
  have hRR' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR
  have hQ : ∀ i, (A⁻¹ * Pᴴ * R⁻¹ * P) * N i = N i * (A⁻¹ * Pᴴ * R⁻¹ * P) := by
    intro i
    obtain ⟨i', hi⟩ := adj i
    have hNA : N i * A⁻¹ = A⁻¹ * (N i')ᴴ := by
      calc N i * A⁻¹ = A⁻¹ * (A * N i) * A⁻¹ := by rw [← Matrix.mul_assoc, hAA', Matrix.one_mul]
        _ = A⁻¹ * ((N i')ᴴ * A) * A⁻¹ := by rw [hi]
        _ = A⁻¹ * (N i')ᴴ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hAA, Matrix.mul_one]
    have e1 : Pᴴ * (M i')ᴴ = (N i')ᴴ * Pᴴ := by
      rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hPN]
    have hMR : M i * R = R * (M i')ᴴ := by
      rw [← hRdef]
      calc M i * (P * A⁻¹ * Pᴴ) = M i * P * A⁻¹ * Pᴴ := by simp only [Matrix.mul_assoc]
        _ = P * N i * A⁻¹ * Pᴴ := by rw [← hPN i]
        _ = P * (N i * A⁻¹) * Pᴴ := by simp only [Matrix.mul_assoc]
        _ = P * (A⁻¹ * (N i')ᴴ) * Pᴴ := by rw [hNA]
        _ = P * A⁻¹ * ((N i')ᴴ * Pᴴ) := by simp only [Matrix.mul_assoc]
        _ = P * A⁻¹ * (Pᴴ * (M i')ᴴ) := by rw [e1]
        _ = P * A⁻¹ * Pᴴ * (M i')ᴴ := by simp only [Matrix.mul_assoc]
    have hRM : R⁻¹ * M i = (M i')ᴴ * R⁻¹ := by
      calc R⁻¹ * M i = R⁻¹ * (M i * R) * R⁻¹ := by
            rw [Matrix.mul_assoc R⁻¹, Matrix.mul_assoc (M i), hRR, Matrix.mul_one]
        _ = R⁻¹ * (R * (M i')ᴴ) * R⁻¹ := by rw [hMR]
        _ = (M i')ᴴ * R⁻¹ := by rw [← Matrix.mul_assoc R⁻¹ R, hRR', Matrix.one_mul]
    calc (A⁻¹ * Pᴴ * R⁻¹ * P) * N i = A⁻¹ * Pᴴ * R⁻¹ * (P * N i) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * Pᴴ * R⁻¹ * (M i * P) := by rw [hPN]
      _ = A⁻¹ * Pᴴ * (R⁻¹ * M i) * P := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * Pᴴ * ((M i')ᴴ * R⁻¹) * P := by rw [hRM]
      _ = A⁻¹ * (Pᴴ * (M i')ᴴ) * R⁻¹ * P := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * ((N i')ᴴ * Pᴴ) * R⁻¹ * P := by rw [e1]
      _ = N i * A⁻¹ * Pᴴ * R⁻¹ * P := by rw [hNA]; simp only [Matrix.mul_assoc]
      _ = N i * (A⁻¹ * Pᴴ * R⁻¹ * P) := by simp only [Matrix.mul_assoc]
  have hcomm : ∀ i, Commute (linF N i) (Matrix.toLin' (A⁻¹ * Pᴴ * R⁻¹ * P)) :=
    fun i => linF_commute (hQ i).symm
  have hQu : (A⁻¹ * Pᴴ * R⁻¹ * P) *ᵥ u' ∈ Col.eigSum (linF N) C' := Col.eigSum_le_comap hcomm C' hu'
  have key : star (P *ᵥ u) ⬝ᵥ R⁻¹ *ᵥ (P *ᵥ u') = star u ⬝ᵥ A *ᵥ ((A⁻¹ * Pᴴ * R⁻¹ * P) *ᵥ u') := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec]
    congr 2
    simp only [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  rw [key]
  exact cx_eig_orth N A hA adj hc hs hCC hu hQu
end Formalism.IndefR.Cx.EigenprojectionMatrices
