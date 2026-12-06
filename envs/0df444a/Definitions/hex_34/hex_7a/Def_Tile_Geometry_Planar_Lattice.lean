-- Prove2me | Definitions.hex_34.hex_7a.Def_Tile_Geometry_Planar_Lattice
-- name    : Tile_Geometry_Planar_Lattice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:11:30.189772+00:00
-- url     : https://prove2.me/theorems/347a9bcb-0307-47ad-9da0-1df94d56ba40
-- title:
--   Tile.Geometry.Planar.Lattice
-- statement:
--   The common 4× planar microgrid.
--
--   Definition layer of module `Tile.Geometry.Planar.Lattice` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Planar/Lattice.lean

import Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Tile

namespace Geometry

namespace Planar

/-- A point of the common planar microgrid (plan D9: tile `(x, y)` at `(4x, 4y)`). -/
abbrev Point := ℤ × ℤ

namespace Point

/-- The coordinates of a planar tile position, read as a microgrid point at scale one. -/
def ofPosition (p : Position 2) : Point := (p 0, p 1)

@[simp] theorem ofPosition_fst (p : Position 2) : (ofPosition p).1 = p 0 := rfl

@[simp] theorem ofPosition_snd (p : Position 2) : (ofPosition p).2 = p 1 := rfl

theorem ofPosition_injective : Function.Injective ofPosition := by
  intro p q h
  have h0 : p 0 = q 0 := congrArg Prod.fst h
  have h1 : p 1 = q 1 := congrArg Prod.snd h
  funext i
  fin_cases i
  · exact h0
  · exact h1

end Point

/-- Nearest-neighbour unit step of the microgrid, written coordinatewise. -/
def UnitStep (p q : Point) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)

instance (p q : Point) : Decidable (UnitStep p q) := by
  unfold UnitStep; infer_instance

namespace UnitStep

theorem symm {p q : Point} (h : UnitStep p q) : UnitStep q p := by
  unfold UnitStep at *; omega

end UnitStep

/-- A tile direction as a unit microgrid vector. -/
def stepVector (e : Direction 2) : Point := Point.ofPosition e.step

theorem stepVector_cases (e : Direction 2) :
    stepVector e = (1, 0) ∨ stepVector e = (-1, 0) ∨
      stepVector e = (0, 1) ∨ stepVector e = (0, -1) := by
  obtain ⟨axis, sign⟩ := e
  fin_cases axis <;> cases sign <;>
    simp [stepVector, Point.ofPosition, Direction.step, AxisSign.coefficient, Pi.single_apply]

theorem unitStep_add_stepVector (x : Point) (e : Direction 2) :
    UnitStep x (x + stepVector e) := by
  obtain ⟨a, b⟩ := x
  rcases stepVector_cases e with h | h | h | h <;> simp [UnitStep, h] <;> omega

/-- **Incidence adapter.** Microgrid unit steps between scale-one images are exactly the
project's grid adjacency of tile positions. -/
theorem unitStep_ofPosition_iff {p q : Position 2} :
    UnitStep (Point.ofPosition p) (Point.ofPosition q) ↔ Adjacent p q := by
  constructor
  · intro h
    have mk : ∀ e : Direction 2, q 0 = p 0 + e.step 0 → q 1 = p 1 + e.step 1 →
        Adjacent p q := by
      intro e h0 h1
      refine ⟨e, ?_⟩
      funext i
      fin_cases i
      · simpa [Position.translate, add_comm] using h0
      · simpa [Position.translate, add_comm] using h1
    simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact mk ⟨0, .positive⟩ (by simp [h0, Direction.step, AxisSign.coefficient])
        (by simp [h1, Direction.step])
    · exact mk ⟨0, .negative⟩ (by simp [h0, Direction.step, AxisSign.coefficient, sub_eq_add_neg])
        (by simp [h1, Direction.step])
    · exact mk ⟨1, .positive⟩ (by simp [h0, Direction.step])
        (by simp [h1, Direction.step, AxisSign.coefficient])
    · exact mk ⟨1, .negative⟩ (by simp [h0, Direction.step])
        (by simp [h1, Direction.step, AxisSign.coefficient, sub_eq_add_neg])
  · rintro ⟨e, rfl⟩
    have h := unitStep_add_stepVector (Point.ofPosition p) e
    have heq : Point.ofPosition (Position.translate e.step p) =
        Point.ofPosition p + stepVector e := by
      simp [Point.ofPosition, stepVector, Position.translate, add_comm]
    rw [heq]
    exact h

/-- Tile position `(x, y)` on the 4× microgrid: `(4x, 4y)`. -/
def scale4Position (p : Position 2) : Point := (4 * p 0, 4 * p 1)

/-- Midpoint of the microgrid images of two tile positions; for an east bond
`(x, y)`–`(x + 1, y)` it is `(4x + 2, 4y)`. -/
def scale4Midpoint (p q : Position 2) : Point := (2 * (p 0 + q 0), 2 * (p 1 + q 1))

end Planar

end Geometry

end Tile


