-- Prove2me | Definitions.hex_00.hex_b2.Def_Tile_Geometry_Position_part2
-- name    : Tile_Geometry_Position_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-21T23:59:38.958152+00:00
-- url     : https://prove2.me/theorems/00b2374c-aea0-403c-b65a-a6aaf5bd9622
-- title:
--   Tile.Geometry.Position (part 2)
-- statement:
--   Integer lattice positions and translations.
--
--   Second part of the definition layer of module `Tile.Geometry.Position` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_Geometry_Position`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Geometry/Position.lean

import Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic

namespace Tile

namespace Geometry

/-- The lattice origin. -/
def Position.origin {d : ℕ} : Position d := 0

@[simp]
theorem Position.origin_apply {d : ℕ} (i : Fin d) :
    (Position.origin : Position d) i = 0 := rfl

/-- Lattice translations commute because displacement addition is commutative. -/
theorem Position.translate_commute {d : ℕ} (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate v (Position.translate u p) := by
  ext i
  simp only [Position.translate_apply]
  ac_rfl

@[simp]
theorem Position.translate_neg_left {d : ℕ} (v p : Position d) :
    Position.translate v (Position.translate (-v) p) = p := by
  simpa using Position.translate_neg (-v) p

@[simp]
theorem Position.translate_sub_translate {d : ℕ} (v p q : Position d) :
    Position.translate v p - Position.translate v q = p - q := by
  ext i
  exact add_sub_add_left_eq_sub (p i) (q i) (v i)

end Geometry

end Tile


