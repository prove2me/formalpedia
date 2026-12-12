-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.sumNat_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:35:36.096812+00:00
-- url     : https://prove2.me/submissions/39fc9b65-79a2-4b29-8007-21ec03fdbd18

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i ≤ g i) : sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))
