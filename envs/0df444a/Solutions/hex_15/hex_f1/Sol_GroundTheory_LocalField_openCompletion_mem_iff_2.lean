-- Prove2me | solution 2 for GroundTheory.LocalField.openCompletion.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:27:56.990759+00:00
-- url     : https://prove2.me/submissions/7cbe0624-2c1e-4069-b09f-ad99e29999c0

import Mathlib
import Definitions.hex_7d.hex_a4.Def_GroundTheory_LocalFields_OpenCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.LocalField.openCompletion
variable {G}
omit [IsTopologicalGroup G]
theorem solution {a : ∀ H : openFiniteIndex G, G ⧸ (H : Subgroup G)} :
    a ∈ openCompletion G ↔
      ∀ (H H' : openFiniteIndex G) (h : (H : Subgroup G) ≤ H'), quotientMapOfLE h (a H) = a H' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
