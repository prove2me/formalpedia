-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sum1_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:03:09.298273+00:00
-- url     : https://prove2.me/submissions/4f73dabc-3402-4997-904a-7d7a32a3240c

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open EigenvalueLocalizationRootGeometry

theorem solution : ∀ n : Nat, sum1 (fun _ => (0 : Int)) n = 0 := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp [sum1, ih]
