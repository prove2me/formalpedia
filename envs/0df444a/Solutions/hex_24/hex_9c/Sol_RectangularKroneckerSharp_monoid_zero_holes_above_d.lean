-- Prove2me | solution 1 for RectangularKroneckerSharp.monoid_zero_holes_above_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:00:14.652844+00:00
-- url     : https://prove2.me/submissions/af11077e-f54a-441c-8efd-c153aa4c86ed

import Mathlib.Tactic

theorem solution (S : Nat → Prop) (d : Nat) (hd : d ≥ 1)
    (hadd : ∀ a b, S a → S b → S (a + b))
    (hwin : ∀ r, d ≤ r → r < 2 * d → S r) :
    ∀ n, d ≤ n → S n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 2 * d
    · exact hwin n hn h
    · have h1 := ih (n - d) (by omega) (by omega)
      have h2 := hadd _ _ h1 (hwin d le_rfl (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at h2
