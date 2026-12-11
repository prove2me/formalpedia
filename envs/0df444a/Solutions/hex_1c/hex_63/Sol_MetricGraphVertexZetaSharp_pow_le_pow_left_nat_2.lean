-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.pow_le_pow_left_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:27:03.898905+00:00
-- url     : https://prove2.me/submissions/d25ce704-a747-4bd0-ac49-fe4108da13e2

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution {a b : Nat} (h : a <= b) : ∀ n : Nat, a ^ n <= b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul (solution h n) h
