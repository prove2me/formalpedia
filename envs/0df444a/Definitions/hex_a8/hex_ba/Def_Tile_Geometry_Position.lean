-- Prove2me | Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
-- name    : Tile_Geometry_Position
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:09:16.7743+00:00
-- url     : https://prove2.me/theorems/a8ba6411-e03f-4848-84be-b2b3e364ec50
-- title:
--   Tile.Geometry.Position
-- statement:
--   Integer lattice positions and translations.
--
--   Definition layer of module `Tile.Geometry.Position` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Position.lean

import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic

namespace Tile

namespace Geometry

/-- A point of the `d`-dimensional integer lattice `ℤᵈ`. -/
abbrev Position (d : ℕ) := Fin d → ℤ

/-- Translate a lattice point by an integer displacement. -/
def Position.translate {d : ℕ} (v p : Position d) : Position d := v + p

@[simp]
theorem Position.translate_apply {d : ℕ} (v p : Position d) (i : Fin d) :
    Position.translate v p i = v i + p i := rfl

@[simp]
theorem Position.translate_neg {d : ℕ} (v p : Position d) :
    Position.translate (-v) (Position.translate v p) = p := by
  ext i
  calc
    -v i + (v i + p i) = (-v i + v i) + p i :=
      (add_assoc (-v i) (v i) (p i)).symm
    _ = p i := by simp

/-- Translating by a fixed vector is injective. -/
theorem Position.translate_injective {d : ℕ} (v : Position d) :
    Function.Injective (Position.translate v) := by
  intro p q h
  have h' := congrArg (Position.translate (-v)) h
  simpa using h'

end Geometry

end Tile


