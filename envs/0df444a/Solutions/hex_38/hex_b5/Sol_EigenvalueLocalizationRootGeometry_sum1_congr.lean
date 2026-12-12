-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sum1_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:04:30.552478+00:00
-- url     : https://prove2.me/submissions/730ba013-af7b-4e63-baf3-9cf5f1abec7f

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open EigenvalueLocalizationRootGeometry

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k = g k) → sum1 f n = sum1 g n := by
  intro n
  induction n with
  | zero => intro _; simp [sum1]
  | succ n ih =>
    intro h
    simp only [sum1]
    have := ih (fun k a b => h k a (by omega))
    have := h (n+1) (by omega) le_rfl
    omega
