-- Prove2me | Definitions.hex_ac.hex_ec.Def_Tile_Negative_ThreeD_FiniteAlphabet
-- name    : Tile_Negative_ThreeD_FiniteAlphabet
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:40:56.933479+00:00
-- url     : https://prove2.me/theorems/acec96ae-e4cd-46af-a748-9a461e1f7aa3
-- title:
--   Tile.Negative.ThreeD.FiniteAlphabet
-- statement:
--   The three-dimensional signature alphabet, from the finite tile set.
--
--   Definition layer of module `Tile.Negative.ThreeD.FiniteAlphabet` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/FiniteAlphabet.lean

import Definitions.hex_83.hex_4f.Def_Tile_Negative_ThreeD_FlatMovie
import Definitions.hex_e8.hex_54.Def_Tile_Negative_FiniteAlphabet

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

section Alphabet

variable {Label : Type*} [DecidableEq Label]

/-- The number of sampled cuts the three-dimensional counting argument must
exceed, computed from the system's own finite inventory.  This replaces
`Fintype.card (FlatMovieSignatureCode3 scale Label)` and needs no instance on
`Label`. -/
def signatureBoundOf3 (scale : ℕ+) (S : System 3 Label) : ℕ :=
  (flatCodeFinset (Fintype.card (ArmSlot3 scale)) (systemGlues S)).card

end Alphabet

end ThreeD

end Negative

end Tile


