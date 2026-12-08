-- Prove2me | solution 1 for FreeProbCore.precision_barrier_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:57:31.86469+00:00
-- url     : https://prove2.me/submissions/444f7f54-7499-4301-96e6-e2afd1c8f9bd

import Definitions.hex_84.hex_79.Def_FreeProbCore_8B4TNQ

open FreeProbCore

theorem solution (b n : Nat) (h : 2 * b < n) :
    pow2 b * pow2 b < pow2 n := by
  have hadd : ∀ u v : Nat, pow2 (u + v) = pow2 u * pow2 v := by
    intro u v; induction u with
    | zero => simp [pow2]
    | succ u ih =>
      have h1 : u + 1 + v = (u + v) + 1 := by omega
      rw [h1]; change 2 * pow2 (u + v) = (2 * pow2 u) * pow2 v; rw [ih, Nat.mul_assoc]
  have hpos : ∀ m : Nat, 1 ≤ pow2 m := by
    intro m; induction m with
    | zero => exact Nat.le_refl 1
    | succ m ih => unfold pow2; omega
  have hmono : ∀ {u v : Nat}, u < v → pow2 u < pow2 v := by
    intro u v huv; induction v with
    | zero => omega
    | succ v ih =>
      change pow2 u < 2 * pow2 v
      by_cases heq : u = v
      · subst heq; have := hpos u; omega
      · have := ih (by omega); have := hpos v; omega
  rw [← hadd b b]
  apply hmono
  omega
