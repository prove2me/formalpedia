-- Prove2me | solution 1 for GlobalTheory.FieldSize.exists_sz_typeNorm_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:01:55.612829+00:00
-- url     : https://prove2.me/submissions/46c852c5-ebe5-44e2-9740-1ba4ef516647

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSize
import Theorems.hex_68.hex_77.Thm_GlobalTheory_FieldSize_exists_eq_top_of_root_step
import Theorems.hex_87.hex_1c.Thm_GlobalTheory_FieldSize_Sz_weaken
import Theorems.hex_4c.hex_91.Thm_GlobalTheory_FieldSize_typeNormMod_pow
import Theorems.hex_f4.hex_7b.Thm_GlobalTheory_FieldSize_GenTypeNorm_root
import Theorems.hex_87.hex_5a.Thm_GlobalTheory_FieldSize_HasTypeNormGen_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_d4.Thm_GlobalTheory_T_field_size_adjoin_kth_root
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
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.Mem
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize
namespace GlobalTheory.FieldSize
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (r : (E →+* ℂ) → ℕ) (n : ℕ), (∀ τ, r τ + r (ComplexEmbedding.conjugate τ) = n) → ∀ (F : IntermediateField ℚ ℂ) (a b : ℝ), Sz F a b → (∀ (τ : E →+* ℂ) x, τ x ∈ F) → ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ Sz F' (a + Real.log (classNumber E)) (b + Real.log (classNumber E)) ∧ ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], F' ≤ K → ∀ 𝔞 : Ideal (𝓞 E), 𝔞 ≠ ⊥ → ∃ β : K, β ≠ 0 ∧ Submodule.span (𝓞 K) {β} = ∏ τ : E →+* ℂ, Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, (x : ℂ) = τ (a : E)} ^ r τ ∧ ∀ σ : K →+* ℂ, ‖σ β‖ ^ 2 = (Ideal.absNorm 𝔞 : ℝ) ^ n := by
  intro E _ _ _ _ r n hr F a b hF hE
  have key := exists_eq_top_of_root_step (typeNormClasses hr)
    (fun i j hij c ⟨I, hI, h⟩ => ⟨I, hI, h.mono hij⟩) (fun i t => Sz i.1 (a + t) (b + t))
    (fun i s t hst h => h.weaken (by linarith) (by linarith)) ?_ _ ⟨F, hE⟩ 0 rfl (by simpa using hF)
  · obtain ⟨j, hj, hS, htop⟩ := key
    have hle : Real.log ((typeNormClasses hr ⟨F, hE⟩).index) ≤ Real.log (classNumber E) := by
      refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ?_
      have := Nat.le_of_dvd Nat.card_pos (typeNormClasses hr ⟨F, hE⟩).index_dvd_card
      rw [Nat.card_eq_fintype_card] at this
      exact_mod_cast this
    refine ⟨j.1, hj, Sz.weaken hS (by linarith) (by linarith), fun K _ hK 𝔞 h𝔞 => ?_⟩
    have : NumberField K := NumberField.mk
    let I : (Ideal (𝓞 E))⁰ := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞⟩
    obtain ⟨J, hJ, hJ'⟩ : ClassGroup.mk0 I ∈ typeNormClasses hr j := htop ▸ Subgroup.mem_top _
    obtain ⟨β, h0, hβ⟩ := HasTypeNormGen.hasTypeNormGen_of_class_eq hr j.2 hJ.symm hJ'
    exact ⟨IntermediateField.inclusion hK β, (map_ne_zero _).2 h0, hβ K hK⟩
  · rintro ⟨L, hL⟩ t c k hS hk ⟨J, hJ, hJ'⟩
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    obtain ⟨y, hy0, hy⟩ := HasTypeNormGen.hasTypeNormGen_of_class_eq hr hL (I := I ^ k) (by rw [map_pow, hJ]) hJ'
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ k = (y : ℂ) := IsAlgClosed.exists_pow_nat_eq _ hk
    have : FiniteDimensional ℚ L := hS.1
    have : NumberField L := NumberField.mk
    have h1 : typeNormMod r L (I : Ideal (𝓞 E)) ^ k = Submodule.span (𝓞 L) {y} := by
      rw [← typeNormMod_pow L hL]
      exact (hy L le_rfl).1.symm
    have h2 := GlobalTheory.T.field_size_adjoin_kth_root L _ _ k y _ z hS hk hy0 h1 hz
    have hzm : z ∈ L ⊔ ℚ⟮z⟯ := (le_sup_right : ℚ⟮z⟯ ≤ L ⊔ ℚ⟮z⟯) (IntermediateField.mem_adjoin_simple_self ℚ z)
    have hle : L ≤ L ⊔ ℚ⟮z⟯ := le_sup_left
    have hz0 : (⟨z, hzm⟩ : (L ⊔ ℚ⟮z⟯ : IntermediateField ℚ ℂ)) ≠ 0 := by
      intro h
      have h' : z = 0 := congrArg Subtype.val h
      rw [h', zero_pow hk.ne'] at hz
      exact hy0 (Subtype.ext hz.symm)
    refine ⟨⟨L ⊔ ℚ⟮z⟯, fun τ x => hle (hL τ x)⟩, hle, by simpa only [add_assoc] using h2, I, rfl,
      ⟨z, hzm⟩, hz0, fun K _ hK => ?_⟩
    refine GenTypeNorm.root (fun τ x => hK (hle (hL τ x))) hk ((map_ne_zero _).2 hz0) ?_
    have h3 := hy K (hle.trans hK)
    have h4 : IntermediateField.inclusion hK ⟨z, hzm⟩ ^ k = IntermediateField.inclusion (hle.trans hK) y :=
      Subtype.ext hz
    rw [h4]
    exact h3
end GlobalTheory.FieldSize
