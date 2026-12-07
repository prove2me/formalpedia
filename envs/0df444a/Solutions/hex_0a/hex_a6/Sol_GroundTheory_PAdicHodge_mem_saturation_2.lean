-- Prove2me | solution 2 for GroundTheory.PAdicHodge.mem_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:24.667037+00:00
-- url     : https://prove2.me/submissions/7619f355-fde7-4cf8-8401-ef620ef6d92d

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
theorem solution {x : M} : x ∈ saturation N ↔ ∃ r : R, r ≠ 0 ∧ r • x ∈ N := by 
  exact Iff.rfl
