-- Prove2me | solution 1 for Tile.Witness.T18.roleAt_eq_some_of_bottomValue
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:38:14.888541+00:00
-- url     : https://prove2.me/submissions/ff215ef0-d12d-4035-bc49-5737e4470108

import Mathlib.Tactic.FinCases
import Definitions.hex_47.hex_0c.Def_Tile_Witness_T18_Shape
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Witness.T18.Shape
section

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem bottomValue_second_negative {branch : Branch}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : bottomValue branch p = some role) : p 1 < 0 := by
  cases branch <;> simp [bottomValue, bottomArmValue] at hvalue <;> aesop <;>
    omega

end T18

end Witness

end Tile



end

-- source: Tile.Witness.T18.ShapeDynamics
section

namespace Tile

namespace Witness

namespace T18

open ATAM

/-- Upper-branch support lies strictly above the x-axis. -/
theorem topValue_eq_none_of_nonpositive (branch : Branch)
    (p : Geometry.Position 2) (hy : p 1 ≤ 0) : topValue branch p = none := by
  have h1 (x : ℤ) : p ≠ point x 1 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h2 (x : ℤ) : p ≠ point x 2 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h3 (x : ℤ) : p ≠ point x 3 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hrow : p 1 ≠ 3 := by omega
  cases branch <;> simp [topValue, topArmValue, h1, h2, h3, hrow]

/-- A lower-track value is visible because the upper track is confined above
the axis. -/
theorem roleAt_eq_some_of_bottomValue_proof {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : bottomValue shape.bottom p = some role) :
    roleAt shape p = some role := by
  have hnegative := bottomValue_second_negative hvalue
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 1
    simp at this
    omega
  have htop := topValue_eq_none_of_nonpositive shape.top p (by omega)
  simp [roleAt, horigin, htop, hvalue]

end T18

end Witness

end Tile



end

section
open Tile in
open Tile.Witness in
open Tile.Witness.T18 in
open Tile.ATAM in
theorem solution :
    ∀ {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : bottomValue shape.bottom p = some role),
    roleAt shape p = some role :=
  @Tile.Witness.T18.roleAt_eq_some_of_bottomValue_proof
end
