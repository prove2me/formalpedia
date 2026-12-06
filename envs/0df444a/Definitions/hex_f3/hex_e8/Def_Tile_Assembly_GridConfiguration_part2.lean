-- Prove2me | Definitions.hex_f3.hex_e8.Def_Tile_Assembly_GridConfiguration_part2
-- name    : Tile_Assembly_GridConfiguration_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:02:25.893656+00:00
-- url     : https://prove2.me/theorems/f3e8f648-78dd-4b5d-b9e4-3fefafaac993
-- title:
--   Tile.Assembly.GridConfiguration (part 2)
-- statement:
--   Integer-grid configuration operations.
--
--   Second part of the definition layer of module `Tile.Assembly.GridConfiguration` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_Assembly_GridConfiguration`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Assembly/GridConfiguration.lean

import Definitions.hex_a2.hex_30.Def_Tile_Assembly_GridConfiguration
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Definitions.hex_70.hex_d6.Def_Tile_Geometry_Window_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod

namespace Tile

namespace Configuration

@[simp]
theorem translate_apply {d : ℕ} {α : Type*} (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) (p : Geometry.Position d) :
    c.translate v (Geometry.Position.translate v p) = c p := by
  simp [translate, Geometry.Position.translate]

/-- Translating a one-cell placement translates exactly its target cell. -/
theorem translate_place {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α)
    (p : Geometry.Position d) (value : α) :
    (c.place p value).translate v =
      (c.translate v).place (Geometry.Position.translate v p) value := by
  funext q
  by_cases hq : q = Geometry.Position.translate v p
  · subst q
    rw [translate_apply]
    simp
  · have hpreimage : q - v ≠ p := by
      intro h
      apply hq
      ext i
      have hi := congrFun h i
      simp only [Pi.sub_apply] at hi
      simp only [Geometry.Position.translate_apply]
      omega
    simp [translate, place, hq, hpreimage]

end Configuration

end Tile


