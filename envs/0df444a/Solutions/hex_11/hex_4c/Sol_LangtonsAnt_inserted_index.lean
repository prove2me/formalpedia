-- Prove2me | solution 1 for LangtonsAnt.inserted_index
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:30.237764+00:00
-- url     : https://prove2.me/submissions/37466df0-9117-43b0-8442-b6913a050751

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

open LangtonsAnt in
theorem solution {P n k : Nat} (hP : 0 < P) (hn : 0 < n) (hk : k ≤ P * n) :
    ∃ j i, j < n ∧ i ≤ P ∧ k = P * j + i := by
  by_cases h : k = P * n
  · refine ⟨n - 1, P, by omega, Nat.le_refl P, ?_⟩
    have e : (n - 1).succ = n := by omega
    rw [h, ← Nat.mul_succ, e]
  · refine ⟨k / P, k % P, ?_, Nat.le_of_lt (Nat.mod_lt k hP), (Nat.div_add_mod k P).symm⟩
    exact Nat.div_lt_of_lt_mul (by omega)
