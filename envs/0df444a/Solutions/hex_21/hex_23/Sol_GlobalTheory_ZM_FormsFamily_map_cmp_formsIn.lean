-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.map_cmp_formsIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:07:44.189418+00:00
-- url     : https://prove2.me/submissions/d2368d80-9f0f-4c42-bae5-568f31f70c8e

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_57.hex_73.Thm_GlobalTheory_ZM_FormsFamily_cmp_tmul
import Theorems.hex_2d.hex_59.Thm_GlobalTheory_ZM_FormsFamily_map_homogeneousComponent
import Theorems.hex_55.hex_df.Thm_GlobalTheory_ZM_FormsFamily_mem_span_of_mem_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution (B : Type) [CommRing B] [Algebra R B] (I : Ideal (MvPolynomial σ R))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) (e : ℕ) :
    ((formsIn I e).baseChange B).map (cmp B e) =
      homogeneousSubmodule σ B e ⊓ (I.map (map (algebraMap R B))).restrictScalars B := by
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    rw [TensorProduct.mk_apply, cmp_tmul, one_smul]
    exact ⟨IsHomogeneous.map F.2 _, Ideal.mem_map_of_mem _ hF⟩
  · rintro F ⟨hF, hFI⟩
    have h1 := mem_span_of_mem_map _ I hFI
    rw [← homogeneousComponent_eq_self hF]
    clear hF hFI
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨1 ⊗ₜ ⟨homogeneousComponent e y, homogeneousComponent_mem e y⟩,
        Submodule.tmul_mem_baseChange_of_mem _ (hI y hy e), ?_⟩
      rw [cmp_tmul, one_smul, map_homogeneousComponent]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
end GlobalTheory.ZM.FormsFamily
