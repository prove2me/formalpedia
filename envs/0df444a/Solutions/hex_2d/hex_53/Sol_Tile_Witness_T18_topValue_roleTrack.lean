-- Prove2me | solution 1 for Tile.Witness.T18.topValue_roleTrack
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:40:22.301267+00:00
-- url     : https://prove2.me/submissions/d88980df-403d-4be9-9867-a7b874df9f9a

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

theorem topValue_roleTrack_proof {branch : Branch} {p : Geometry.Position 2}
    {role : Role} (hvalue : topValue branch p = some role) :
    role.track = .top := by
  cases branch <;> simp [topValue, topArmValue] at hvalue <;> aesop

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
    {role : Role} (hvalue : topValue branch p = some role),
    role.track = .top :=
  @Tile.Witness.T18.topValue_roleTrack_proof
end
