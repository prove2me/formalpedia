-- Prove2me | solution 1 for GlobalTheory.Forms.level_le_level_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:00:45.535906+00:00
-- url     : https://prove2.me/submissions/8fc59131-9547-48d6-8bd4-0b81b74fb3de

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_14.hex_d1.Thm_GlobalTheory_Forms_level_mono
import Theorems.hex_84.hex_48.Thm_GlobalTheory_Forms_level_mul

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
theorem _root_.solution {M N : ℤ} (h : M ∣ N) (L : Submodule ℤ (Bil Y ℤ)) :
    level N L ≤ level M L := by
  obtain ⟨k, rfl⟩ := h
  rw [level_mul]
  exact level_mono M (level_le k L)
end GlobalTheory.Forms
