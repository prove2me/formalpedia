-- Prove2me | solution 1 for Tile.Witness.T18.bondStrength_eq_two_iff_strongForward
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:41:15.373749+00:00
-- url     : https://prove2.me/submissions/575d408d-4a7f-40f6-944c-7c0989db93a3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Definitions.hex_61.hex_96.Def_Tile_Witness_T18_Frontier
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Witness.T18.Audit
section

namespace Tile

namespace Witness

namespace T18

open ATAM

/-- The four page directions exhaust the dimension-generic direction type. -/
theorem direction_eq_page_direction (direction : Geometry.Direction 2) :
    direction = north ∨ direction = east ∨
      direction = south ∨ direction = west := by
  rcases direction with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> simp [north, east, south, west]

end T18

end Witness

end Tile



end

-- source: Tile.Witness.T18.Frontier
section

namespace Tile

namespace Witness

namespace T18

open ATAM

/-- The finite strength-two match table is exactly a forward edge or the
same edge viewed in reverse. -/
theorem bondStrength_eq_two_iff_strongForward_proof (child parent : Role)
    (direction : Geometry.Direction 2) :
    bondStrength gluePhysics.interactionLaw
        (tile child) (tile parent) direction = 2 ↔
      StrongForward child direction parent ∨
        StrongForward parent direction.opposite child := by
  rcases direction_eq_page_direction direction with
    rfl | rfl | rfl | rfl <;>
    cases child <;> cases parent <;> decide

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
    ∀ (child parent : Role)
    (direction : Geometry.Direction 2),
    bondStrength gluePhysics.interactionLaw
        (tile child) (tile parent) direction = 2 ↔
      StrongForward child direction parent ∨
        StrongForward parent direction.opposite child :=
  @Tile.Witness.T18.bondStrength_eq_two_iff_strongForward_proof
end
