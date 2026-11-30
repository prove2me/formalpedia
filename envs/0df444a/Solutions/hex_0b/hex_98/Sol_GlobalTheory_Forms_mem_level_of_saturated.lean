-- Prove2me | solution 1 for GlobalTheory.Forms.mem_level_of_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:15:19.093633+00:00
-- url     : https://prove2.me/submissions/324c171d-7eb0-47cd-9454-5e2d40873413

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_Forms_smul_mem_level
import Theorems.hex_14.hex_d1.Thm_GlobalTheory_Forms_level_mono
import Theorems.hex_f2.hex_2b.Thm_GlobalTheory_Forms_mem_level_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {Y Y' : Type*} [AddCommGroup Y] [AddCommGroup Y']
namespace GlobalTheory.Forms
theorem _root_.solution {M : ℤ} {L : Submodule ℤ (Bil Y ℤ)}
    (hL : IsSaturatedSubmodule L) {b : Bil Y ℤ} :
    b ∈ level M L ↔ b ∈ L ∧ ∀ y y', M ∣ b y y' := by
  rw [← mem_level_top]
  refine ⟨fun h => ⟨level_le M L h, level_mono M le_top h⟩, ?_⟩
  rintro ⟨hb, c, -, rfl⟩
  rcases eq_or_ne M 0 with rfl | hM
  · exact ⟨0, L.zero_mem, by simp⟩
  · exact smul_mem_level M (hL.mem_of_smul_mem hM hb)
end GlobalTheory.Forms
