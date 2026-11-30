-- Prove2me | solution 1 for GlobalTheory.FamAlg.map_part_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:03:57.821558+00:00
-- url     : https://prove2.me/submissions/0d72b331-0eb4-4be0-8152-37c60536de5b

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
import Theorems.hex_6e.hex_66.Thm_GlobalTheory_FamAlg_map_homogeneousComponent
import Theorems.hex_ca.hex_71.Thm_GlobalTheory_FamAlg_mem_span_of_mem_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
namespace GlobalTheory.FamAlg
theorem _root_.solution {σ R : Type} (K : Type) [CommRing R] [CommRing K] [Algebra R K]
    (J : Ideal (MvPolynomial σ R)) (e : ℕ) (hJ : ∀ F ∈ J, homogeneousComponent e F ∈ J)
    (θ : K ⊗[R] homogeneousSubmodule σ R e ≃ₗ[K] homogeneousSubmodule σ K e)
    (hθ : ∀ F, (θ (1 ⊗ₜ F)).1 = map (algebraMap R K) F.1) :
    ((part J e).baseChange K).map θ.toLinearMap = part (J.map (map (algebraMap R K))) e := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span, Submodule.map_span_le]
    rintro _ ⟨F, hF, rfl⟩
    show (θ (1 ⊗ₜ F)).1 ∈ J.map _
    rw [hθ]
    exact Ideal.mem_map_of_mem _ hF
  · intro F hF
    have h1 := mem_span_of_mem_map _ J hF
    have h2 : ∀ G ∈ Submodule.span K (map (algebraMap R K) '' (J : Set (MvPolynomial σ R))),
        (homogeneousComponent e).codRestrict _ (homogeneousComponent_mem e) G ∈
          ((part J e).baseChange K).map θ.toLinearMap := by
      intro G hG
      refine Submodule.span_le (p := (((part J e).baseChange K).map θ.toLinearMap).comap
        ((homogeneousComponent e).codRestrict _ (homogeneousComponent_mem e))) |>.2 ?_ hG
      rintro _ ⟨H, hH, rfl⟩
      refine ⟨1 ⊗ₜ ⟨_, homogeneousComponent_mem e H⟩,
        Submodule.tmul_mem_baseChange_of_mem _ (hJ H hH), Subtype.ext ?_⟩
      exact (hθ _).trans (map_homogeneousComponent _ _ _).symm
    convert h2 _ h1
    exact Subtype.ext (by simp [homogeneousComponent_of_mem F.2])
end GlobalTheory.FamAlg
