-- Prove2me | solution 2 for QEC.Coding.SmallSetExpansion.sum_outgoingCount_eq_crossCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:29.669485+00:00
-- url     : https://prove2.me/submissions/16147035-e89f-4195-a36a-0aebc45a10db

import Definitions.hex_9e.hex_96.Def_QEC_Coding_ExpanderCodes_SmallSetExpansion
import Mathlib.Data.Nat.Log
import Definitions.hex_2a.hex_c2.Def_QEC_Coding_ExpanderCodes_SmallSetExpansionSquare
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.SmallSetExpansion
universe u
variable {V : Type u}
theorem solution
    (M : WeightedGraph V) (A T : Finset V) :
    (∑ x ∈ A, outgoingCount M T x) = crossCount M A T := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
