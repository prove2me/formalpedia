-- Prove2me | solution 1 for GrassmannianExcessCore.hilbert_layer_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:32:17.653579+00:00
-- url     : https://prove2.me/submissions/07dd4243-2dac-4072-ad38-5a0b82025ae7

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem solution (d : Nat) (hd : 1 ≤ d) :
    ∀ s : Nat, sumNat s (fun k => binom (d - 1 + k.val) (d - 1)) = binom (d - 1 + s) d
  | 0 => by
    simp only [sumNat, Nat.add_zero]
    have hlt : d - 1 < d := by omega
    -- binom m n = 0 whenever m < n
    have hzero : ∀ a b : Nat, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a' ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [binom]
          rw [ih b' (by omega), ih (b' + 1) (by omega)]
    exact (hzero (d - 1) d hlt).symm
  | s + 1 => by
    simp only [sumNat]
    have ih := solution d hd s
    rw [ih]
    have h1 : d - 1 + (s + 1) = (d - 1 + s) + 1 := by omega
    have h2 : d = (d - 1) + 1 := by omega
    conv => rhs; rw [h1, h2]
    simp only [binom]
    have h3 : d - 1 + 1 = d := by omega
    rw [h3, Nat.add_comm]
