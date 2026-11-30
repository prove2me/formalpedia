-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_statePos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:04:36.283163+00:00
-- url     : https://prove2.me/submissions/a1fde73b-522a-409c-af44-c9aedf38e90e

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec statePos := Nat.Primrec.left.comp Nat.Primrec.right
end Scott1980.Neighborhood
