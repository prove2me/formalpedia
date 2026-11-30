-- Prove2me | solution 1 for GroundTheory.PAdicHodge.saturation_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:45.188898+00:00
-- url     : https://prove2.me/submissions/e63fdefa-f50a-4df0-9356-031f371fbeba

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout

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
namespace GroundTheory.PAdicHodge
theorem _root_.solution (h : N₁ ≤ N₂) : saturation N₁ ≤ saturation N₂ :=
  fun _ ⟨r, hr, hx⟩ => ⟨r, hr, h hx⟩
end GroundTheory.PAdicHodge
