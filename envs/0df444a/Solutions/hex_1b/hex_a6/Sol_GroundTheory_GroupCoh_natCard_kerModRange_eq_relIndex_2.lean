-- Prove2me | solution 2 for GroundTheory.GroupCoh.natCard_kerModRange_eq_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:36.742319+00:00
-- url     : https://prove2.me/submissions/6ad616d4-4e7e-46f3-8f8f-f77bb5f65718

import Mathlib
import Definitions.hex_48.hex_4f.Def_GroundTheory_TateCohomology_HerbrandRep
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_47.hex_7f.Def_GroundTheory_TateCohomology_HerbrandTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
universe u
open CategoryTheory
theorem solution {A : Type*} [AddCommGroup A] (f g : A →+ A) :
    Nat.card (KerModRange f g) = g.range.relIndex f.ker := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
