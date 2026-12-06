-- Prove2me | Definitions.hex_64.hex_e8.Def_Tile_Geometry_Face_part3
-- name    : Tile_Geometry_Face_part3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:19:41.955429+00:00
-- url     : https://prove2.me/theorems/64e8ae16-9c6a-4b9c-802f-7fbc37bf1be2
-- title:
--   Tile.Geometry.Face (part 3)
-- statement:
--   Oriented grid faces.
--
--   Part 3 of the definition layer of module `Tile.Geometry.Face` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Geometry/Face.lean

import Definitions.hex_86.hex_d2.Def_Tile_Geometry_Face_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod

namespace Tile

namespace Geometry

namespace Face

/-- Translation of oriented faces is injective. -/
theorem translate_injective {d : ℕ} (v : Position d) :
    Function.Injective (translate v) := by
  intro first second heq
  apply Face.ext
  · exact Position.translate_injective v
      (congrArg Face.cell heq)
  · simpa [translate] using congrArg Face.direction heq

end Face

end Geometry

end Tile


