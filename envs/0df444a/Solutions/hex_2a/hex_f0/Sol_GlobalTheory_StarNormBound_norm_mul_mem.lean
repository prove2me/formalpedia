-- Prove2me | solution 1 for GlobalTheory.StarNormBound.norm_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:42.612885+00:00
-- url     : https://prove2.me/submissions/3091a212-687d-46e9-82d9-9dd53340ffde

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Theorems.hex_ce.hex_68.Thm_GlobalTheory_StarNormBound_norm_mem
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)
namespace GlobalTheory.StarNormBound
theorem _root_.solution (t : E) {s : E} (hs : s ∈ normSums σ) : σ t * t * s ∈ normSums σ := by
  induction hs using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    have h : σ t * t * (σ b * b) = σ (t * b) * (t * b) := by rw [map_mul]; ring
    rw [h]
    exact norm_mem σ _
  | zero => rw [mul_zero]; exact (normSums σ).zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact (normSums σ).add_mem hx hy
end GlobalTheory.StarNormBound
