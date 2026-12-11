-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.binomNat_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:25:15.940212+00:00
-- url     : https://prove2.me/submissions/2654fe9c-3da4-4935-9417-fb68e320047d

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution : ∀ n : Nat, binomNat n n = 1 := by
  have z : ∀ m k, m < k → binomNat m k = 0 := by
    intro m; induction m with
    | zero => intro k hk; cases k with
      | zero => omega
      | succ _ => simp [binomNat]
    | succ a iha => intro k hk; cases k with
      | zero => omega
      | succ b => show binomNat a b + binomNat a (b+1) = 0; rw [iha b (by omega), iha (b+1) (by omega)]
  intro n; induction n with
  | zero => simp [binomNat]
  | succ j ihj =>
    show binomNat j j + binomNat j (j+1) = 1
    rw [ihj, z j (j+1) (by omega)]
