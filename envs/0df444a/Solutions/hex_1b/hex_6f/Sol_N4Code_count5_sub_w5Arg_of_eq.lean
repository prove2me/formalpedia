-- Prove2me | solution 1 for N4Code.count5_sub_w5Arg_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:02.911845+00:00
-- url     : https://prove2.me/submissions/e7b856df-ffa8-4acf-aaa4-e53f4e4dc02f

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (heq : count C 6 + 2 * w5Arg C w6 = count C 5 + 2 * w6) :
    count C 5 - w5Arg C w6 = (count C 5 + count C 6) / 2 - w6 := by
  unfold w5Arg at heq ⊢
  by_cases h56 : count C 5 ≤ count C 6
  · have hsub_even : Even (count C 6 - count C 5) := (Nat.even_sub h56).2 hpar35.symm
    rcases hsub_even with ⟨k, hk⟩
    have hk2 : count C 6 - count C 5 = 2 * k := by omega
    have hdiv : (count C 6 - count C 5) / 2 = k := by
      rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
    rw [if_pos h56, hdiv]
    rw [if_pos h56, hdiv] at heq
    have h6 : count C 6 = count C 5 + 2 * k := by omega
    have hsum2 : (count C 5 + count C 6) / 2 = count C 5 + k := by
      rw [h6]
      rw [show count C 5 + (count C 5 + 2 * k) = 2 * (count C 5 + k) by omega]
      rw [Nat.mul_div_right (count C 5 + k) (by decide : 0 < 2)]
    rw [hsum2]
    omega
  · have hsub_even : Even (count C 5 - count C 6) :=
      (Nat.even_sub (le_of_lt (lt_of_not_ge h56))).2 hpar35
    rcases hsub_even with ⟨k, hk⟩
    have hk2 : count C 5 - count C 6 = 2 * k := by omega
    have hdiv : (count C 5 - count C 6) / 2 = k := by
      rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
    rw [if_neg h56, hdiv]
    have h5 : count C 5 = count C 6 + 2 * k := by omega
    have hsum2 : (count C 5 + count C 6) / 2 = count C 6 + k := by
      rw [h5]
      rw [show count C 6 + 2 * k + count C 6 = 2 * (count C 6 + k) by omega]
      rw [Nat.mul_div_right (count C 6 + k) (by decide : 0 < 2)]
    rw [hsum2]
    omega
end N4Code
