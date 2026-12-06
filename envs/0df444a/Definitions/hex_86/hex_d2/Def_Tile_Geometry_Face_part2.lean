-- Prove2me | Definitions.hex_86.hex_d2.Def_Tile_Geometry_Face_part2
-- name    : Tile_Geometry_Face_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:01:36.804198+00:00
-- url     : https://prove2.me/theorems/86d22735-4a8a-49e5-8c47-1124cbc3038a
-- title:
--   Tile.Geometry.Face (part 2)
-- statement:
--   Oriented grid faces.
--
--   Second part of the definition layer of module `Tile.Geometry.Face` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_Geometry_Face`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Geometry/Face.lean

import Definitions.hex_c1.hex_f9.Def_Tile_Geometry_Face
import Definitions.hex_00.hex_b2.Def_Tile_Geometry_Position_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod

namespace Tile

namespace Geometry

namespace Face

/-- Translate the owning cell of a face while preserving its direction. -/
def translate {d : ℕ} (v : Position d) (f : Face d) : Face d :=
  ⟨Position.translate v f.cell, f.direction⟩

@[simp]
theorem translate_cell {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate v).cell = Position.translate v f.cell := rfl

@[simp]
theorem translate_direction {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate v).direction = f.direction := rfl

/-- Translating a face translates the cell on its far side by the same vector. -/
theorem translate_neighbor {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate v).neighbor = Position.translate v f.neighbor := by
  ext i
  simp only [neighbor_apply, translate_direction, translate_cell,
    Position.translate_apply]
  ac_rfl

end Face

end Geometry

end Tile


