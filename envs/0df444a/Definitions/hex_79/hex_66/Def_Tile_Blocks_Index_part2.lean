-- Prove2me | Definitions.hex_79.hex_66.Def_Tile_Blocks_Index_part2
-- name    : Tile_Blocks_Index_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:14:38.763861+00:00
-- url     : https://prove2.me/theorems/79660b83-60f9-487e-8693-68de92602172
-- title:
--   Tile.Blocks.Index (part 2)
-- statement:
--   Euclidean macroblock coordinates.
--
--   Part 2 of the definition layer of module `Tile.Blocks.Index` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Blocks/Index.lean

import Definitions.hex_2e.hex_f5.Def_Tile_Blocks_Index
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Tile

namespace Blocks

/-- Physical origin of a macroblock. -/
def origin {d : ℕ} (scale : ℕ+) (q : Geometry.Position d) :
    Geometry.Position d := fun i => scaleInt scale * q i

end Blocks

end Tile


