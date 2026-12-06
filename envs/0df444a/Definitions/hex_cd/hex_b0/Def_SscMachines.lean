-- Prove2me | Definitions.hex_cd.hex_b0.Def_SscMachines
-- name    : SscMachines
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:51.805892+00:00
-- url     : https://prove2.me/theorems/cdb0c47c-574a-5ad8-81cd-b9f4a9ad2b43
-- title:
--   Finite-state Turing-machine computation, time and space
-- statement:
--   Time counts successful transitions of Mathlib's single-tape TM0. Space is the size of an interval containing the entire input and every position visited by the head until it halts.

import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Real.Basic

namespace Ssc

/-- Four symbols suffice to encode inputs and outputs. The first symbol is the blank. -/
inductive Symbol
  | blank | zero | one | sep
  deriving DecidableEq, Inhabited

/-- A finite-state, one-tape deterministic machine in Mathlib's Post–Turing model. -/
abbrev Machine (q : ℕ) := Turing.TM0.Machine Symbol (Fin (q + 1))
abbrev Cfg (q : ℕ) := Turing.TM0.Cfg Symbol (Fin (q + 1))

/-- Displacement, in cells, of the head on one actual transition. -/
def displacement {q : ℕ} (M : Machine q) (c : Cfg q) : ℤ :=
  match M c.q c.Tape.head with
  | some (_, .move .left) => -1
  | some (_, .move .right) => 1
  | _ => 0

/-- Run exactly t successful TM0 transitions, recording the position relative to the input head.
Once the machine halts, requesting another transition returns none. -/
def after {q : ℕ} (M : Machine q) (input : List Symbol) : ℕ → Option (Cfg q × ℤ)
  | 0 => some (Turing.TM0.init input, 0)
  | t + 1 => do
    let (c, pos) ← after M input t
    let next ← Turing.TM0.step M c
    return (next, pos + displacement M c)

/-- The output starts at the final head and ends at the first separator. -/
def outputAt {q : ℕ} (c : Cfg q) (bits : List Bool) : Prop :=
  (∀ (i : Fin bits.length), c.Tape.nth (i.val : ℤ) =
    (if bits[i] then Symbol.one else Symbol.zero)) ∧
  c.Tape.nth (bits.length : ℤ) = Symbol.sep

/-- A halting computation with a prescribed answer. The transition count is t. Space is
the size of one interval containing the input and every visited cell, including both endpoints.
Counting the input in the space bound preserves polynomial space. -/
def HaltsUsing {q : ℕ} (M : Machine q) (input : List Symbol)
    (answer : List Bool → Prop) (t space : ℕ) : Prop :=
  ∃ (c : Cfg q) (pos lo hi : ℤ) (bits : List Bool),
    after M input t = some (c, pos) ∧ Turing.TM0.step M c = none ∧
    outputAt c bits ∧ answer bits ∧ lo ≤ 0 ∧ (input.length : ℤ) ≤ hi + 1 ∧
    (hi - lo + 1).toNat ≤ space ∧
    ∀ (j : ℕ), j ≤ t → ∀ (d : Cfg q) (p : ℤ),
      after M input j = some (d, p) → lo ≤ p ∧ p ≤ hi

end Ssc


