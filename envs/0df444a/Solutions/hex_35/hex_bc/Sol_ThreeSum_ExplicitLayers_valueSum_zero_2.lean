-- Prove2me | solution 2 for ThreeSum.ExplicitLayers.valueSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:45.292021+00:00
-- url     : https://prove2.me/submissions/29fc402f-1c86-4f07-a32b-3c3e24db1167

import Definitions.hex_52.hex_fc.Def_Submission_ThreeSum_SignedLeaf
import Definitions.hex_21.hex_29.Def_Submission_ThreeSum_SparseBoxes
import Definitions.hex_55.hex_64.Def_Submission_ThreeSum_ExplicitLayers
set_option autoImplicit false
open ThreeSum ThreeSum.ExplicitLayers
open Finset ThreeSum.SubsetAddress
open scoped BigOperators
theorem solution {W : ℕ} (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ) :
    valueSum Q weight 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
