-- Prove2me | solution 1 for Scott1980.Neighborhood.meetFold_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:37.61932+00:00
-- url     : https://prove2.me/submissions/59f4bfd5-f6bc-4e74-a91b-9b99015b191c

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)
namespace Scott1980.Neighborhood
theorem _root_.solution : meetFold P cons [] = Nat.pair 1 P.masterIdx := rfl
end Scott1980.Neighborhood
