-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.binomNat_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:25:18.675194+00:00
-- url     : https://prove2.me/submissions/b572d577-c532-48e0-9b48-16fc25c933be

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution : ∀ n : Nat, binomNat n n = 1
  | 0 => rfl
  | n + 1 => by
    have hzero : ∀ a b : Nat, a < b → binomNat a b = 0 := by
      intro a
      induction a with
      | zero =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' => rfl
      | succ a' ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [binomNat]
          rw [ih b' (by omega), ih (b' + 1) (by omega)]
    simp only [binomNat]
    rw [solution n, hzero n (n + 1) (by omega)]
