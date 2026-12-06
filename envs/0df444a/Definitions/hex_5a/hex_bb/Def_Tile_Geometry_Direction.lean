-- Prove2me | Definitions.hex_5a.hex_bb.Def_Tile_Geometry_Direction
-- name    : Tile_Geometry_Direction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:09:55.323381+00:00
-- url     : https://prove2.me/theorems/5abbfd09-f854-4bda-9bc2-b161a4a58936
-- title:
--   Tile.Geometry.Direction
-- statement:
--   Signed coordinate directions.
--
--   Definition layer of module `Tile.Geometry.Direction` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/Direction.lean

import Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod

namespace Tile

namespace Geometry

/-- The sign of a coordinate direction. -/
inductive AxisSign where
  | negative
  | positive
  deriving DecidableEq, Repr

namespace AxisSign

instance : Fintype AxisSign where
  elems := {negative, positive}
  complete s := by cases s <;> simp

/-- The integer coefficient carried by a signed unit direction. -/
def coefficient : AxisSign → ℤ
  | negative => -1
  | positive => 1

/-- Reverse a signed direction. -/
def opposite : AxisSign → AxisSign
  | negative => positive
  | positive => negative

@[simp]
theorem opposite_opposite (s : AxisSign) : s.opposite.opposite = s := by
  cases s <;> rfl

@[simp]
theorem coefficient_opposite (s : AxisSign) :
    s.opposite.coefficient = -s.coefficient := by
  cases s <;> rfl

theorem coefficient_ne_zero (s : AxisSign) : s.coefficient ≠ 0 := by
  cases s <;> decide

/-- The integer coefficient remembers the sign. -/
theorem coefficient_injective : Function.Injective coefficient := by
  intro s t h
  cases s <;> cases t <;> simp [coefficient] at h ⊢

end AxisSign

/-- One of the `2d` oriented faces of a `d`-dimensional grid cell. -/
@[ext]
structure Direction (d : ℕ) where
  axis : Fin d
  sign : AxisSign
  deriving DecidableEq, Repr

namespace Direction

/-- The data equivalence used to enumerate directions without quotienting
or searching through displacement vectors. -/
def equivProd {d : ℕ} : Direction d ≃ Fin d × AxisSign where
  toFun e := (e.axis, e.sign)
  invFun e := ⟨e.1, e.2⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

instance {d : ℕ} : Fintype (Direction d) :=
  Fintype.ofEquiv (Fin d × AxisSign) equivProd.symm

/-- The integer unit displacement represented by a direction. -/
def step {d : ℕ} (e : Direction d) : Position d :=
  Pi.single e.axis e.sign.coefficient

/-- The direction on the other side of the same grid face. -/
def opposite {d : ℕ} (e : Direction d) : Direction d :=
  ⟨e.axis, e.sign.opposite⟩

@[simp]
theorem opposite_axis {d : ℕ} (e : Direction d) : e.opposite.axis = e.axis := rfl

@[simp]
theorem opposite_sign {d : ℕ} (e : Direction d) :
    e.opposite.sign = e.sign.opposite := rfl

@[simp]
theorem opposite_opposite {d : ℕ} (e : Direction d) : e.opposite.opposite = e := by
  cases e with
  | mk axis sign =>
      simp [opposite]

/-- A face and its reverse are never the same oriented face.  This is the
asymmetry every directed-socket argument rests on: a tile that offers a glue
on face `e` cannot also be the tile that receives it on face `e`. -/
theorem opposite_ne_self {d : ℕ} (e : Direction d) : e.opposite ≠ e := by
  intro hx
  have hs : e.sign.opposite = e.sign := congrArg Direction.sign hx
  cases hsg : e.sign <;> rw [hsg] at hs <;> exact absurd hs (by decide)

@[simp]
theorem step_axis {d : ℕ} (e : Direction d) :
    e.step e.axis = e.sign.coefficient := by
  simp [step]

/-- Reversing a direction negates its displacement vector. -/
@[simp]
theorem step_opposite {d : ℕ} (e : Direction d) : e.opposite.step = -e.step := by
  ext i
  by_cases h : i = e.axis
  · subst i
    simp [step]
  · simp [step, h]

theorem step_ne_zero {d : ℕ} (e : Direction d) : e.step ≠ 0 := by
  intro h
  have haxis := congrFun h e.axis
  exact e.sign.coefficient_ne_zero (by simpa using haxis)

/-- Signed axes have distinct displacement vectors. This supplies the unique
orientation hidden by drawings of a grid edge. -/
theorem step_injective {d : ℕ} : Function.Injective (@step d) := by
  intro e f hstep
  have haxis : e.axis = f.axis := by
    by_contra hne
    have hcoord := congrFun hstep e.axis
    have hright : f.step e.axis = 0 := by
      simp [step, hne]
    exact e.sign.coefficient_ne_zero (by
      calc
        e.sign.coefficient = e.step e.axis := (step_axis e).symm
        _ = f.step e.axis := hcoord
        _ = 0 := hright)
  have hsign : e.sign = f.sign := by
    apply AxisSign.coefficient_injective
    have hcoord := congrFun hstep e.axis
    simpa [step, haxis] using hcoord
  exact Direction.ext haxis hsign

end Direction

end Geometry

end Tile


