-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.chebyshev_inner
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:21:05.756471+00:00
-- url     : https://prove2.me/submissions/ad2c753a-e202-4042-b349-16bf3a991968

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (x y : Nat → Int) (a b : Int) :
    ∀ n : Nat,
      sum1 (fun i => (x i - a) * (y i - b)) n
        = sum1 (fun i => x i * y i) n - b * sum1 x n - a * sum1 y n + (n : Int) * a * b
  | 0 => by simp [sum1]
  | k + 1 => by
    have ih := solution x y a b k
    rw [sum1, sum1, sum1, sum1]
    have hcast : (((k + 1 : Nat) : Int)) = (k : Int) + 1 := by omega
    rw [hcast]
    grind
