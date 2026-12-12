-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.pow_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:18:51.881884+00:00
-- url     : https://prove2.me/submissions/39b73195-7406-4a16-ba0d-a73090b54743

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (x : Int) (hx : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := solution x hx k
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Int.mul_nonneg ih hx
