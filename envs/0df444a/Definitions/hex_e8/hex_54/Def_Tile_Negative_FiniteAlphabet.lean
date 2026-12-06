-- Prove2me | Definitions.hex_e8.hex_54.Def_Tile_Negative_FiniteAlphabet
-- name    : Tile_Negative_FiniteAlphabet
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:36:41.149616+00:00
-- url     : https://prove2.me/theorems/e8549487-3a3c-4780-baae-b3bf3971e516
-- title:
--   Tile.Negative.FiniteAlphabet
-- statement:
--   A finite signature alphabet from the finite tile set.
--
--   Definition layer of module `Tile.Negative.FiniteAlphabet` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/FiniteAlphabet.lean

import Definitions.hex_d0.hex_20.Def_Tile_Negative_FlatMovie

namespace Tile

namespace Negative

open ATAM

section Palette

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The finite set of glue labels occurring on some oriented face of some tile
of the system's inventory.  Derived from `S` alone — in particular it does not
mention any run, which matters because the selection bound is consumed
*before* the run exists. -/
def systemGlues (S : System d Label) : Finset Label :=
  S.tileSet.biUnion fun tile =>
    (Finset.univ : Finset (Geometry.Direction d)).biUnion fun direction =>
      (tile direction).toFinset

end Palette

section Alphabet

variable {Label : Type*} [DecidableEq Label]

/-- The codes whose every recorded label comes from `palette`.  This replaces
`Fintype.card (FlatMovieSignatureCode scale Label)` by the cardinality of an
explicit `Finset` of codes, so no instance on `Label` is needed. -/
def flatCodeFinset (slots : ℕ) (palette : Finset Label) :
    Finset (PaddedFlatMovieCode slots Label) :=
  Fintype.piFinset fun _ =>
    Finset.insertNone ((Finset.univ : Finset (Fin slots)) ×ˢ palette)

/-- The number of sampled cuts the counting argument must exceed, computed from
the system's own finite inventory.  This is the `Fintype`-free replacement for
`Fintype.card (FlatMovieSignatureCode scale Label)`. -/
def signatureBoundOf (scale : ℕ+) (S : System 2 Label) : ℕ :=
  (flatCodeFinset (Fintype.card (ArmSlot2 scale)) (systemGlues S)).card

end Alphabet

end Negative

end Tile


