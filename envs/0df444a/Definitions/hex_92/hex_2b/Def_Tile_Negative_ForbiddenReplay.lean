-- Prove2me | Definitions.hex_92.hex_2b.Def_Tile_Negative_ForbiddenReplay
-- name    : Tile_Negative_ForbiddenReplay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:26:58.588224+00:00
-- url     : https://prove2.me/theorems/922b0c3c-03d1-41b7-a3ed-5624a4cb56e1
-- title:
--   Tile.Negative.ForbiddenReplay
-- statement:
--   The clean-mapping endpoint of Figure 7.
--
--   Definition layer of module `Tile.Negative.ForbiddenReplay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ForbiddenReplay.lean

import Definitions.hex_1b.hex_01.Def_Tile_Simulation_Productions
import Definitions.hex_0d.hex_7a.Def_Tile_Witness_T18_Envelope

namespace Tile

namespace Negative

open ATAM

open Witness.T18

/-- The only geometric property of a target slice needed by the clean replay
endpoint.  It is deliberately separate from additive/retraction structure:
an arbitrary additive embedding need not preserve the grid's unit metric. -/
def ReflectsFaceNeighborhood {targetDim simulatorDim : ℕ}
    (slice : Blocks.SliceEmbedding targetDim simulatorDim) : Prop :=
  ∀ p q,
    Blocks.WithinOneFace (slice.embed p) (slice.embed q) →
      Blocks.WithinOneFace p q

end Negative

end Tile


