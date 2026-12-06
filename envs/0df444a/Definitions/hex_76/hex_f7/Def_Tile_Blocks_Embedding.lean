-- Prove2me | Definitions.hex_76.hex_f7.Def_Tile_Blocks_Embedding
-- name    : Tile_Blocks_Embedding
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:00:45.689803+00:00
-- url     : https://prove2.me/theorems/76f728ab-828f-41a1-98db-6b265b0e5f42
-- title:
--   Tile.Blocks.Embedding
-- statement:
--   Typed target slices inside simulator grids.
--
--   Definition layer of module `Tile.Blocks.Embedding` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Blocks/Embedding.lean

import Definitions.hex_00.hex_b2.Def_Tile_Geometry_Position_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.FinCases

namespace Tile

namespace Blocks

/-- A distinguished copy of a target lattice inside a simulator lattice.

`targetDim` comes first: `embed` sends target macroblock coordinates to the
simulator grid, while `project` forgets auxiliary simulator coordinates.  Both
maps are additive so scale-aligned translation laws do not require extra
geometric assumptions. -/
@[ext]
structure SliceEmbedding (targetDim simulatorDim : ℕ) where
  embed : Geometry.Position targetDim →+ Geometry.Position simulatorDim
  project : Geometry.Position simulatorDim →+ Geometry.Position targetDim
  project_embed : Function.LeftInverse project embed

namespace SliceEmbedding

variable {targetDim simulatorDim : ℕ}

/-- A simulator macroblock lies on the distinguished target slice exactly
when embedding its projection recovers it. -/
def OnSlice (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position simulatorDim) : Prop :=
  e.embed (e.project p) = p

theorem embed_injective (e : SliceEmbedding targetDim simulatorDim) :
    Function.Injective e.embed :=
  e.project_embed.injective

/-- Equal-dimensional simulation uses no coordinate repair. -/
def sameDimension (d : ℕ) : SliceEmbedding d d where
  embed := AddMonoidHom.id _
  project := AddMonoidHom.id _
  project_embed _ := rfl

@[simp]
theorem sameDimension_embed (d : ℕ) (p : Geometry.Position d) :
    (sameDimension d).embed p = p := rfl

@[simp]
theorem sameDimension_project (d : ℕ) (p : Geometry.Position d) :
    (sameDimension d).project p = p := rfl

@[simp]
theorem sameDimension_onSlice (d : ℕ) (p : Geometry.Position d) :
    (sameDimension d).OnSlice p := rfl

/-- Canonical embedding of a two-dimensional target macrogrid into the
`z = 0` plane of a three-dimensional simulator macrogrid. -/
def plane2In3 : SliceEmbedding 2 3 where
  embed :=
    { toFun := fun p => ![p 0, p 1, 0]
      map_zero' := by
        ext i
        fin_cases i <;> rfl
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> rfl }
  project :=
    { toFun := fun p => ![p 0, p 1]
      map_zero' := by
        ext i
        fin_cases i <;> rfl
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> rfl }
  project_embed p := by
    ext i
    fin_cases i <;> rfl

@[simp]
theorem plane2In3_embed (p : Geometry.Position 2) :
    plane2In3.embed p = ![p 0, p 1, 0] := rfl

@[simp]
theorem plane2In3_project (p : Geometry.Position 3) :
    plane2In3.project p = ![p 0, p 1] := rfl

/-- For the repaired 2D-in-3D interpretation, being on the canonical
macroblock slice is exactly having macroblock height zero. -/
theorem plane2In3_onSlice_iff (p : Geometry.Position 3) :
    plane2In3.OnSlice p ↔ p 2 = 0 := by
  constructor
  · intro hp
    have hcoord := congrFun hp 2
    simpa [OnSlice, plane2In3] using hcoord.symm
  · intro hz
    unfold OnSlice
    ext i
    fin_cases i <;> simp [plane2In3, hz]

end SliceEmbedding

end Blocks

end Tile


