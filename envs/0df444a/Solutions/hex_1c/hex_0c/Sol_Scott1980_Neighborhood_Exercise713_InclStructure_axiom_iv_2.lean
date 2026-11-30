-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise713.InclStructure.axiom_iv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:13:23.258462+00:00
-- url     : https://prove2.me/submissions/8949ab52-ebcd-4fae-8d75-a4b9df4bf8ba

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
theorem _root_.solution (n m : ℕ) (h : I.CONS n m) : ∃ k, I.MEET n m k  := by
  exact ⟨I.meetIdx n m, fun j => I.meetIdx_spec h j⟩

