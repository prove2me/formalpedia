-- Prove2me | solution 1 for TorusFiniteDiffCore.fwdDiff_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:34:48.504238+00:00
-- url     : https://prove2.me/submissions/17fe4ef8-b53e-4297-a4bf-d348bf1b7269

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem solution (k : Nat) (x : Int) : fwdDiff k (fun _ => 0) x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    unfold fwdDiff
    rw [ih (x + 1), ih x]
    omega
