-- Prove2me | solution 1 for LovaszTriangleFree.cubic_moment_hoffman_vertex_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:45:31.820014+00:00
-- url     : https://prove2.me/submissions/431507b9-8e46-4012-b489-cd5dcceaa4eb

import Mathlib
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (n d m : Nat)
    (hm : 0 < m)
    (hd : 0 < d)
    (hn : d ≤ n)
    (hcauchy : d ≤ m * m)
    (hcubic : d * d < m * (n - d)) :
    (m + d) * (d * d) < m * m * m * n ∧ (2 * m < d → 16 ≤ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left] at hcubic
  have h1 : d * (d * d) < m * m * (m * k) := by nlinarith [Nat.mul_le_mul_left (m*m) (le_refl 1), mul_pos hm hm]
  constructor
  · nlinarith [mul_pos hm hm, mul_pos (mul_pos hm hm) hm, Nat.mul_le_mul_right (d*d) hcauchy, Nat.mul_lt_mul_of_pos_left hcubic (mul_pos hm hm)]
  · intro h2
    by_contra hlt
    push_neg at hlt
    nlinarith [Nat.mul_le_mul_right (d*d) hcauchy]
