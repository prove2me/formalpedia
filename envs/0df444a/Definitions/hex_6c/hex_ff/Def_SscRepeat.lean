-- Prove2me | Definitions.hex_6c.hex_ff.Def_SscRepeat
-- name    : SscRepeat
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:36.141522+00:00
-- url     : https://prove2.me/theorems/6cff620c-1d8a-5a81-baca-718b8b2ff755
-- title:
--   Iteration of a finite-control Turing-machine subroutine
-- statement:
--   Designated completion states re-enter the finite control at state zero on the current tape. All other body transitions are preserved.

import Definitions.hex_e6.hex_0f.Def_SscTapes

namespace Ssc

/-- A halting state designated for another iteration transfers control to state zero.
The handoff writes back the symbol currently under the head. -/
def repeatTM {q : ℕ} (body : Machine q) (again : Fin (q+1) → Bool) : Machine q := fun s x =>
  match body s x with
  | some instr => some instr
  | none => if again s then some (0,.write x) else none

/-- Restart the control on the tape and at the position produced by the previous iteration. -/
def restart {q : ℕ} (z : Cfg q × ℤ) : Cfg q × ℤ := (⟨0,z.1.Tape⟩,z.2)

end Ssc


