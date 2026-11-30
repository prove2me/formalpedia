-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_atomUCodeState
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:13:27.315969+00:00
-- url     : https://prove2.me/submissions/77d220fc-c898-4d19-8f34-0fffb9d705dd

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_e0.hex_4c.Thm_Scott1980_Neighborhood_primrec_atomBase
import Theorems.hex_f5.hex_61.Thm_Scott1980_Neighborhood_primrec_atomStep
import Theorems.hex_c6.hex_3e.Thm_Scott1980_Neighborhood_primrec_datomDec

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec (atomUCodeState P) :=
  (Nat.Primrec.prec primrec_atomBase (primrec_atomStep (primrec_datomDec P))).of_eq fun _t => rfl
end Scott1980.Neighborhood
