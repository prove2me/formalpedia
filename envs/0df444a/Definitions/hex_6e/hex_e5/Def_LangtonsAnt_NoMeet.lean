-- Prove2me | Definitions.hex_6e.hex_e5.Def_LangtonsAnt_NoMeet
-- name    : LangtonsAnt_NoMeet
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:14:31.683884+00:00
-- url     : https://prove2.me/theorems/6ee53b9c-3347-5081-ae10-d28bf180c852
-- title:
--   Langton's ant — NoMeet definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/NoMeet.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Soundness of non-intersection checks ensuring newly placed black cells avoid previously visited footprints.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_NoMeet`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/NoMeet.lean

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox

/-
Two cells of a box that never coincide.

A cell of a box is `c + Σ ν j · v j` (`bcellAt`). `noMeet c₁ c₂` is a test that, if it returns
`true`, implies that the two cells differ for all values of the parameters (`noMeet_sound`). The
test looks at the two diagonal coordinates `x + y` and `x - y` separately. In each of them the
question is whether a number `γ` is a sum `Σ ν j · g j` with natural `ν j`, and the test says no in
three cases: all `g j ≥ 0` and `γ < 0`; all `g j ≤ 0` and `γ > 0`; the greatest common divisor of
the `g j` does not divide `γ`. The test is not complete, and it need not be: it is used to make
sure that the ant of a family does not stand on a cell before a certain time, and if it fails,
the function that uses it gives up.
-/

namespace LangtonsAnt

/-! ### Sums with natural coefficients -/

/-- `Σ ν (i + k) · g k`. -/
def sumN (ν : Nat → Nat) : Nat → List Int → Int
  | _, [] => 0
  | i, g :: gs => (ν i : Int) * g + sumN ν (i + 1) gs

/-- The difference of two lists of numbers, entry by entry; the shorter list goes on with zeros. -/
def diffL : List Int → List Int → List Int
  | [], bs => bs.map (fun b => -b)
  | a :: as, [] => a :: diffL as []
  | a :: as, b :: bs => (a - b) :: diffL as bs

/-! ### Three reasons for which a number is no such sum -/

/-- The greatest common divisor of the numbers of a list. -/
def gcdL : List Int → Nat
  | [] => 0
  | g :: gs => Nat.gcd g.natAbs (gcdL gs)

/-- A test that implies that `γ` is no sum `Σ ν k · g k` with natural numbers `ν k`. -/
def noSol (gs : List Int) (γ : Int) : Bool :=
  (gs.all (fun g => decide (0 ≤ g)) && decide (γ < 0)) ||
  (gs.all (fun g => decide (g ≤ 0)) && decide (0 < γ)) ||
  (if gcdL gs = 0 then decide (γ ≠ 0) else decide (γ % (gcdL gs : Int) ≠ 0))

/-! ### Two cells of a box -/

/-- A test that implies that the two cells differ for all values of the parameters. -/
def noMeet (c₁ c₂ : BCell) : Bool :=
  noSol (diffL (c₁.2.map (fun v => v.x + v.y)) (c₂.2.map (fun v => v.x + v.y)))
      ((c₂.1.x + c₂.1.y) - (c₁.1.x + c₁.1.y)) ||
  noSol (diffL (c₁.2.map (fun v => v.x - v.y)) (c₂.2.map (fun v => v.x - v.y)))
      ((c₂.1.x - c₂.1.y) - (c₁.1.x - c₁.1.y))

end LangtonsAnt


