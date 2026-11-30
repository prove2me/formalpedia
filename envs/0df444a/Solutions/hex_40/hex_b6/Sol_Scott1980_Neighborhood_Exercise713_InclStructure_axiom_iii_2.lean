-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise713.InclStructure.axiom_iii
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:13:22.682158+00:00
-- url     : https://prove2.me/submissions/fd59994d-6b44-4a16-b7d3-666f7f21aae8

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
theorem _root_.solution : ∃ m, ∀ n, I.INCL n m  := by
  exact ⟨I.topIdx, fun n => I.topIdx_spec n⟩

