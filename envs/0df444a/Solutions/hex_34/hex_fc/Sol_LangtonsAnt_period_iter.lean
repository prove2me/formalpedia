-- Prove2me | solution 1 for LangtonsAnt.period_iter
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:59.670682+00:00
-- url     : https://prove2.me/submissions/fbbe01cb-1798-4588-b00b-f92588801748

import Definitions.hex_6f.hex_38.Def_LangtonsAnt_Reduce

open LangtonsAnt in
theorem solution {σ : State} {K Q : Nat} {u : Cell}
    (h : ∀ j, (run (K + j + Q) σ).pos = (run (K + j) σ).pos + u) :
    ∀ (m j : Nat), (run (K + j + Q * m) σ).pos = (run (K + j) σ).pos + Cell.nsmul m u
| 0, j => by
    rw [Nat.mul_zero, Nat.add_zero, Cell.add_nsmul_zero]
  | m + 1, j => by
    have e : K + j + Q * (m + 1) = K + (j + Q * m) + Q := by rw [Nat.mul_succ]; omega
    have e' : K + (j + Q * m) = K + j + Q * m := by omega
    rw [e, h (j + Q * m), e', solution h m j]
    apply Cell.ext <;> simp [Cell.nsmul] <;> rw [Int.add_mul] <;> omega
