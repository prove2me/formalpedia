-- Prove2me | solution 2 for QEC.Coding.BDL26UniformTopOwnerIsolation.markedAdjacent_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:11:29.956247+00:00
-- url     : https://prove2.me/submissions/b2f357ff-be92-4a01-9eb6-ac320cec7766

import Definitions.hex_7e.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_TopOwnerIsolation
import Definitions.hex_44.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformIsolation
import Theorems.hex_48.hex_16.Thm_QEC_Coding_BDL26TopOwnerIsolation_markedAdjacent_iff
attribute [local simp] QEC.Coding.BDL26TopOwnerIsolation.markedAdjacent_iff


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26UniformTopOwnerIsolation
open BDL26FiniteTannerSquare BDL26DecodingGraph MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat) (M : Finset (Node S n))
    (u v : {w : Node S n // w ∈ M}) :
    markedAdjacent S n M u v ↔ (graph S n).adjacent u.val v.val := by 
  exact Iff.rfl
