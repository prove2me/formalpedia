-- Prove2me | solution 1 for GlobalTheory.Mem.RayNo.exists_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:48:12.377602+00:00
-- url     : https://prove2.me/submissions/1684b5a3-02e4-4e7b-9608-7c1fcfc59ea5

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b5.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormOneSevenOneTwo
import Definitions.hex_eb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralOfMemRayI
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
import Theorems.hex_9c.hex_0e.Thm_GlobalTheory_Mem_RayNo_ne_zero_of_sub_one_mem
import Theorems.hex_0e.hex_3d.Thm_GlobalTheory_Mem_RayNo_exists_mem_sub_one
import Theorems.hex_3f.hex_6f.Thm_GlobalTheory_Mem_RayNo_isCoprime_span
import Theorems.hex_be.hex_01.Thm_GlobalTheory_Mem_RayNo_Rel_mul
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_GlobalTheory_Mem_RayData_coe_idealUnit
import Theorems.hex_78.hex_74.Thm_GlobalTheory_Mem_RayData_idealUnit_mul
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
noncomputable section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayNo
open GlobalTheory.Mem.An GlobalTheory.Mem.RayData
variable {K : Type} [Field K] [NumberField K] {𝔮 : Ideal (𝓞 K)}
namespace GlobalTheory.Mem.RayNo
theorem _root_.solution (h𝔮 : 𝔮 ≠ ⊥) (x : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (hx : x ∈ rayI 𝔮) :
    ∃ (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥), IsCoprime I 𝔮 ∧ (idealUnit I hI0)⁻¹ * x ∈ rayP 𝔮 := by
  unfold rayI at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, hxv⟩ := hx
    refine ⟨v.asIdeal, v.ne_bot, ?_, ?_⟩
    · rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      apply hv
      rw [Ideal.dvd_iff_le]
      have e := v.isMaximal.eq_of_le hne le_sup_left
      rw [e]
      exact le_sup_right
    · have e : idealUnit v.asIdeal v.ne_bot = x := Units.ext (by rw [coe_idealUnit, hxv])
      rw [e, inv_mul_cancel]
      exact one_mem _
  | one =>
    refine ⟨⊤, top_ne_bot, Ideal.isCoprime_iff_sup_eq.2 (top_sup_eq _), ?_⟩
    have e : idealUnit (⊤ : Ideal (𝓞 K)) top_ne_bot = 1 :=
      Units.ext (by rw [coe_idealUnit, FractionalIdeal.coeIdeal_top]; rfl)
    rw [e, inv_one, one_mul]
    exact one_mem _
  | mul x y _ _ ihx ihy =>
    obtain ⟨I, hI0, hIc, hIr⟩ := ihx
    obtain ⟨J, hJ0, hJc, hJr⟩ := ihy
    have hIJ : I * J ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]
      exact ⟨hI0, hJ0⟩
    refine ⟨I * J, hIJ, hIc.mul_left hJc, ?_⟩
    rw [idealUnit_mul I J hI0 hJ0 hIJ, mul_inv, mul_mul_mul_comm]
    exact mul_mem hIr hJr
  | inv x _ ihx =>
    obtain ⟨I, hI0, hIc, hIr⟩ := ihx
    obtain ⟨i, hi, hi0, hi1⟩ : ∃ i ∈ I, i ≠ 0 ∧ i - 1 ∈ 𝔮 := by
      by_cases htop : 𝔮 = ⊤
      · obtain ⟨i, hi, hi0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
        exact ⟨i, hi, hi0, by rw [htop]; exact Submodule.mem_top⟩
      · obtain ⟨i, hi, hi1⟩ := exists_mem_sub_one hIc
        exact ⟨i, hi, ne_zero_of_sub_one_mem htop hi1, hi1⟩
    obtain ⟨J, hJ⟩ : I ∣ Ideal.span {i} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hi)
    have hJ0 : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ
      exact hi0 hJ
    have hJc : IsCoprime J 𝔮 := by
      have hc := isCoprime_span (m := 𝔮) hi1
      rw [hJ] at hc
      exact hc.of_mul_left_right
    refine ⟨J, hJ0, hJc, ?_⟩
    have hS : idealUnit (Ideal.span {i}) (span_ne_bot hi0) = idealUnit I hI0 * idealUnit J hJ0 := by
      apply Units.ext
      simp only [Units.val_mul, coe_idealUnit]
      rw [hJ, FractionalIdeal.coeIdeal_mul]
    have hSr : idealUnit (Ideal.span {i}) (span_ne_bot hi0) ∈ rayP 𝔮 :=
      Subgroup.subset_closure ⟨i, hi1, coe_idealUnit _ _⟩
    have key := mul_mem (inv_mem hSr) (inv_mem hIr)
    convert key using 1
    rw [hS, mul_inv, mul_inv, inv_inv, mul_mul_mul_comm, inv_mul_cancel, one_mul]
end GlobalTheory.Mem.RayNo
