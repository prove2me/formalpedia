-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise713.InclStructure.axiom_iv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:59:20.962255+00:00
-- url     : https://prove2.me/submissions/b0b842eb-7dcf-4e85-8dcc-7771e6fd20b4

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
namespace Scott1980.Neighborhood.Exercise713.InclStructure
theorem _root_.solution (n m : ℕ) (h : I.CONS n m) : ∃ k, I.MEET n m k :=
  ⟨I.meetIdx n m, I.meetIdx_spec h⟩
end Scott1980.Neighborhood.Exercise713.InclStructure
