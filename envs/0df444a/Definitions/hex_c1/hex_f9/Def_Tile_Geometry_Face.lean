-- Prove2me | Definitions.hex_c1.hex_f9.Def_Tile_Geometry_Face
-- name    : Tile_Geometry_Face
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:11:07.268346+00:00
-- url     : https://prove2.me/theorems/c1f9fe31-d522-4e3b-979a-06ba96a41900
-- title:
--   Tile.Geometry.Face
-- statement:
--   Oriented grid faces.
--
--   Definition layer of module `Tile.Geometry.Face` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Face.lean

import Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid

namespace Tile

namespace Geometry

/-- An oriented face of a grid cell: its owning cell and outward direction. -/
@[ext]
structure Face (d : ℕ) where
  cell : Position d
  direction : Direction d
  deriving DecidableEq

namespace Face

/-- The oriented face of `p` in direction `e`. -/
def based {d : ℕ} (p : Position d) (e : Direction d) : Face d := ⟨p, e⟩

/-- The cell across an oriented face. -/
def neighbor {d : ℕ} (f : Face d) : Position d :=
  Position.translate f.direction.step f.cell

@[simp]
theorem based_cell {d : ℕ} (p : Position d) (e : Direction d) :
    (based p e).cell = p := rfl

@[simp]
theorem based_direction {d : ℕ} (p : Position d) (e : Direction d) :
    (based p e).direction = e := rfl

@[simp]
theorem based_neighbor {d : ℕ} (p : Position d) (e : Direction d) :
    (based p e).neighbor = Position.translate e.step p := rfl

/-- The same physical face, oriented from the neighboring cell. -/
def mate {d : ℕ} (f : Face d) : Face d :=
  ⟨f.neighbor, f.direction.opposite⟩

@[simp]
theorem neighbor_apply {d : ℕ} (f : Face d) (i : Fin d) :
    f.neighbor i = f.direction.step i + f.cell i := rfl

@[simp]
theorem mate_cell {d : ℕ} (f : Face d) : f.mate.cell = f.neighbor := rfl

@[simp]
theorem mate_direction {d : ℕ} (f : Face d) :
    f.mate.direction = f.direction.opposite := rfl

@[simp]
theorem mate_neighbor {d : ℕ} (f : Face d) : f.mate.neighbor = f.cell := by
  simp [neighbor, mate]

/-- Reversing the orientation twice returns the original face. -/
@[simp]
theorem mate_mate {d : ℕ} (f : Face d) : f.mate.mate = f := by
  apply Face.ext
  · simp
  · simp

end Face

end Geometry

end Tile


