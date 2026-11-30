-- Prove2me | solution 1 for Scott1980.Neighborhood.DprimeUCode_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:11:22.403916+00:00
-- url     : https://prove2.me/submissions/5b0cd293-19b6-4e14-be04-aefb8cfb6f3b

import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Definitions.hex_46.hex_d1.Def_Scott1980_Neighborhood_Theorem88c
import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution : (DprimeUCode P).IsEffectivelyGiven :=
  ⟨DprimeUCodePresentation P⟩
end Scott1980.Neighborhood
