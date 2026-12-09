-- Prove2me | solution 1 for DownwardClosedDelegationCore.sumTo_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:59:24.295826+00:00
-- url     : https://prove2.me/submissions/b4616864-175d-4080-80aa-b154f41d812c

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution (d : Nat) (f : Nat → Int) (h : ∀ k, k ≤ d → 0 ≤ f k) : 0 ≤ sumTo d f := by
  induction d with
  | zero => unfold sumTo; exact h 0 (Nat.le_refl 0)
  | succ d ih =>
    unfold sumTo
    have h1 := ih (fun k hk => h k (Nat.le_trans hk (Nat.le_succ d)))
    have h2 := h (d + 1) (Nat.le_refl (d + 1))
    omega
