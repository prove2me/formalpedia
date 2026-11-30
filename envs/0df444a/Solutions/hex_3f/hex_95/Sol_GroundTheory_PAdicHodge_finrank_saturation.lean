-- Prove2me | solution 1 for GroundTheory.PAdicHodge.finrank_saturation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:48.229914+00:00
-- url     : https://prove2.me/submissions/5c222a4c-974b-4fca-b341-420c10fc8b45

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_86.hex_78.Thm_GroundTheory_PAdicHodge_rank_saturation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N N₁ N₂ : Submodule R M}
variable (N)
namespace GroundTheory.PAdicHodge
theorem _root_.solution : finrank R (saturation N) = finrank R N := by
  simp only [Module.finrank, rank_saturation N]
end GroundTheory.PAdicHodge
