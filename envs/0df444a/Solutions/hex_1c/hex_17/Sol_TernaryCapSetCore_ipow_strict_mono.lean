-- Prove2me | solution 1 for TernaryCapSetCore.ipow_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:03:52.510053+00:00
-- url     : https://prove2.me/submissions/d575dcb2-ac43-4527-b928-58736da5ab7b

import Definitions.hex_29.hex_11.Def_TernaryCapSetCore_90ATV1

open TernaryCapSetCore

theorem solution (a b : Int) (ha : 0 ≤ a) (hab : a < b) (k : Nat) (hk : 1 ≤ k) :
    ipow a k < ipow b k := by
  have hnn : ∀ m : Nat, 0 ≤ ipow a m := by
    intro m; induction m with
    | zero => unfold ipow; omega
    | succ m ih => unfold ipow; exact Int.mul_nonneg ha ih
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero => change a * 1 < b * 1; rw [Int.mul_one, Int.mul_one]; exact hab
    | succ m ih =>
      have hprev := ih (by omega)
      change a * ipow a (m + 1) < b * ipow b (m + 1)
      have hb : 0 < b := by omega
      have h1 : a * ipow a (m + 1) ≤ b * ipow a (m + 1) := by
        have hd : 0 ≤ (b - a) * ipow a (m + 1) := Int.mul_nonneg (by omega) (hnn (m + 1))
        rw [Int.sub_mul] at hd; omega
      have h2 : b * ipow a (m + 1) < b * ipow b (m + 1) := by
        have hd : 0 < b * (ipow b (m + 1) - ipow a (m + 1)) := Int.mul_pos hb (by omega)
        rw [Int.mul_sub] at hd; omega
      omega
