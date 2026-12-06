-- Prove2me | solution 1 for Tile.Witness.T18.bottomValue_roleTrack
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:37:11.105074+00:00
-- url     : https://prove2.me/submissions/f3ae5ceb-cfdc-4d4b-9aee-5cb75e31833f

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

theorem bottomValue_roleTrack_proof {branch : Branch} {p : Geometry.Position 2}
    {role : Role} (hvalue : bottomValue branch p = some role) :
    role.track = .bottom := by
  cases branch <;> simp [bottomValue, bottomArmValue] at hvalue <;> aesop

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
    ∀ {branch : Branch} {p : Geometry.Position 2}
    {role : Role} (hvalue : bottomValue branch p = some role),
    role.track = .bottom :=
  @Tile.Witness.T18.bottomValue_roleTrack_proof
end
