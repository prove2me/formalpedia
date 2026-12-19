-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.A.normChar_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:10:01.490222+00:00
-- url     : https://prove2.me/submissions/a486c3e4-852d-4c4f-a5da-55c36b14f860

import Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NormChar
import Theorems.hex_f5.hex_9c.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_A_exists_lift
import Theorems.hex_d8.hex_a0.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_A_char_eq_one_of_norm
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_00.hex_47.Thm_GlobalTheory_MemLoc_CrisMap_exists_lift
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_MemLoc_SecEx_exists_lift
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_1b.hex_8d.Thm_GroundTheory_Global_IdeleClassGroup_continuous_mk
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_c0.hex_95.Thm_GroundTheory_Global_continuous_ideleClassNorm
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_a8.hex_17.Thm_GroundTheory_Global_isGalois_isCyclic_of_finrank_eq_two
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.A
local notation "𝔸[" K "]" => AdeleRing (𝓞 K) K
variable {E : Type} [Field E] [NumberField E]
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.A
theorem _root_.solution (hE : Module.finrank ℚ E = 2) (ψ : HChar E)
    (h : ∀ (c : E ≃ₐ[ℚ] E) (z : IdeleGroup E), ψ.1 (c • z) = ψ.1 z) :
    ∃ χ : HChar ℚ, ∀ z : IdeleGroup E, ψ.1 z = χ.1 (ideleNorm ℚ E z) := by
  obtain ⟨hG, hC⟩ := isGalois_isCyclic_of_finrank_eq_two (K := ℚ) (L := E) hE
  haveI : IsAbelianGalois ℚ E := { }
  let ψ' : IdeleClassGroup E →* ℂˣ := QuotientGroup.lift _ ψ.1 (by
    rintro _ ⟨k, rfl⟩
    exact ψ.2.2 k)
  have hψ' : Continuous ψ' := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ψ.2.1
  obtain ⟨χ, hχ, hχn⟩ := exists_lift (ideleClassNorm ℚ E) continuous_ideleClassNorm isOpen_range_ideleClassNorm ψ' hψ' (by
    intro x hx
    obtain ⟨z, rfl⟩ := IdeleClassGroup.mk_surjective E x
    rw [MonoidHom.mem_ker, ideleClassNorm_mk] at hx
    obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff _).1 hx
    exact char_eq_one_of_norm hE ψ h z q hq.symm)
  refine ⟨⟨χ.comp (IdeleClassGroup.mk ℚ), hχ.comp (IdeleClassGroup.continuous_mk ℚ), fun k => ?_⟩, fun z => ?_⟩
  · change χ (IdeleClassGroup.mk ℚ (IdeleGroup.diagonal ℚ k)) = 1
    have hm : IdeleClassGroup.mk ℚ (IdeleGroup.diagonal ℚ k) = 1 :=
      (QuotientGroup.eq_one_iff (N := (IdeleGroup.diagonal ℚ).range) _).2 ⟨k, rfl⟩
    rw [hm, map_one]
  · exact (hχn (IdeleClassGroup.mk E z)).symm
end UpperTheory.ConvolutionTheory.RankTwoDescent.A
