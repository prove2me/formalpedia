-- Prove2me | Definitions.hex_83.hex_4f.Def_Tile_Negative_ThreeD_FlatMovie
-- name    : Tile_Negative_ThreeD_FlatMovie
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:37:10.301928+00:00
-- url     : https://prove2.me/theorems/834fdfec-e12b-4a19-886e-b37491ac5b24
-- title:
--   Tile.Negative.ThreeD.FlatMovie
-- statement:
--   Finite signatures for confined flat-arm bond movies, three-dimensional simulator.
--
--   Definition layer of module `Tile.Negative.ThreeD.FlatMovie` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/FlatMovie.lean

import Definitions.hex_d0.hex_20.Def_Tile_Negative_FlatMovie
import Definitions.hex_88.hex_ff.Def_Tile_Negative_ThreeD_FlatInterface

namespace Tile

namespace Negative

namespace ThreeD

variable {Label : Type*} [DecidableEq Label]

/-- Every event of a movie lies in the exact physical carrier of one flat
bottom-arm cut of the three-dimensional simulator.  This is the hypothesis the
confinement layer supplies: it is *proved* from clean-map semantics upstream,
never read off the planar picture. -/
def MovieConfined3 (scale : ℕ+) (cut : ℤ)
    (movie : List (Movies.Batch 3 Label)) : Prop :=
  ∀ batch ∈ movie, ∀ event ∈ batch.events,
    event.face ∈ flatArmFaces3 scale cut

namespace MovieConfined3

end MovieConfined3

/-- The finite chronological signature used for pigeonhole selection. -/
noncomputable def flatMovieSignature3 (scale : ℕ+) (cut : ℤ)
    (movie : List (Movies.Batch 3 Label)) :
    PaddedFlatMovieCode (Fintype.card (ArmSlot3 scale)) Label :=
  padMovieEntries
    ((Movies.eventsOfMovie movie).map (flatEventCode3 scale cut))

end ThreeD

end Negative

end Tile


