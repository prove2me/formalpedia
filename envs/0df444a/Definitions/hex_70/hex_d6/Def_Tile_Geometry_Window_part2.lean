-- Prove2me | Definitions.hex_70.hex_d6.Def_Tile_Geometry_Window_part2
-- name    : Tile_Geometry_Window_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:01:56.13808+00:00
-- url     : https://prove2.me/theorems/70d61e87-8de9-4e66-a9e7-230bbdfb06d5
-- title:
--   Tile.Geometry.Window (part 2)
-- statement:
--   Windows as total side predicates.
--
--   Second part of the definition layer of module `Tile.Geometry.Window` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_Geometry_Window`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Geometry/Window.lean

import Definitions.hex_0b.hex_0d.Def_Tile_Geometry_Window
import Definitions.hex_86.hex_d2.Def_Tile_Geometry_Face_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic

namespace Tile

namespace Geometry

namespace Window

/-- Translate a side predicate by precomposing with inverse translation. -/
def translate {d : ℕ} (v : Position d) (w : Window d) : Window d :=
  fun p => w (p - v)

/-- The exact oriented boundary derived from a total side predicate. -/
def boundary {d : ℕ} (w : Window d) : Set (Face d) :=
  {f | w f.cell ≠ w f.neighbor}

/-- Cells assigned a specified side value. -/
def shore {d : ℕ} (w : Window d) (side : Bool) : Set (Position d) :=
  {p | w p = side}

@[simp]
theorem translate_apply {d : ℕ} (v : Position d) (w : Window d)
    (p : Position d) : w.translate v (Position.translate v p) = w p := by
  simp [translate, Position.translate]

@[simp]
theorem mem_boundary {d : ℕ} (w : Window d) (f : Face d) :
    f ∈ w.boundary ↔ w f.cell ≠ w f.neighbor := Iff.rfl

/-- A physical crossing belongs to the boundary in both orientations. -/
@[simp]
theorem mate_mem_boundary_iff {d : ℕ} (w : Window d) (f : Face d) :
    f.mate ∈ w.boundary ↔ f ∈ w.boundary := by
  simp only [mem_boundary, Face.mate_cell, Face.mate_neighbor]
  exact ne_comm

@[simp]
theorem translate_neg {d : ℕ} (v : Position d) (w : Window d) :
    (w.translate v).translate (-v) = w := by
  funext p
  simp [translate]

end Window

end Geometry

end Tile


