-- Prove2me | Definitions.hex_d0.hex_20.Def_Tile_Negative_FlatMovie
-- name    : Tile_Negative_FlatMovie
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:30:26.347326+00:00
-- url     : https://prove2.me/theorems/d02093f1-d34d-4269-94ec-ce7fe41a545f
-- title:
--   Tile.Negative.FlatMovie
-- statement:
--   Finite signatures for confined flat-arm bond movies.
--
--   Definition layer of module `Tile.Negative.FlatMovie` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/FlatMovie.lean

import Definitions.hex_22.hex_23.Def_Tile_Negative_FlatInterface

namespace Tile

namespace Negative

open Witness.T18

variable {Label : Type*} [DecidableEq Label]

/-- Every event of a movie lies in the exact physical carrier of one flat
bottom-arm cut. -/
def MovieConfined (scale : ℕ+) (cut : ℤ)
    (movie : List (Movies.Batch 2 Label)) : Prop :=
  ∀ batch ∈ movie, ∀ event ∈ batch.events,
    event.face ∈ flatArmFaces scale cut

namespace MovieConfined

end MovieConfined

/-- The finite chronological signature used for pigeonhole selection. -/
noncomputable def flatMovieSignature (scale : ℕ+) (cut : ℤ)
    (movie : List (Movies.Batch 2 Label)) :
    PaddedFlatMovieCode (Fintype.card (ArmSlot2 scale)) Label :=
  padMovieEntries
    ((Movies.eventsOfMovie movie).map (flatEventCode scale cut))

/-- Macroblock cut sampled in one fixed residue class. -/
def sampledCut (base : ℤ) (index : ℕ) : ℤ :=
  base + 3 * index

end Negative

end Tile


