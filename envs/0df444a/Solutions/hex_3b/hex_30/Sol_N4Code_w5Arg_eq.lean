-- Prove2me | solution 1 for N4Code.w5Arg_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:04.861394+00:00
-- url     : https://prove2.me/submissions/da44a6c1-ab90-4e31-8d40-f774869d77ea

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
    (hw6lo : (count C 6 - count C 5) / 2 ≤ w6) :
    count C 6 + 2 * w5Arg C w6 = count C 5 + 2 * w6 := by
  unfold w5Arg
  by_cases h56 : count C 5 ≤ count C 6
  · have hsub_even : Even (count C 6 - count C 5) := (Nat.even_sub h56).2 hpar35.symm
    rcases hsub_even with ⟨k, hk⟩
    have hk2 : count C 6 - count C 5 = 2 * k := by omega
    have hdiv : (count C 6 - count C 5) / 2 = k := by
      rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
    rw [if_pos h56, hdiv]
    have h6 : count C 6 = count C 5 + 2 * k := by omega
    rw [h6]
    omega
  · have hsub_even : Even (count C 5 - count C 6) :=
      (Nat.even_sub (le_of_lt (lt_of_not_ge h56))).2 hpar35
    rcases hsub_even with ⟨k, hk⟩
    have hk2 : count C 5 - count C 6 = 2 * k := by omega
    have hdiv : (count C 5 - count C 6) / 2 = k := by
      rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
    rw [if_neg h56, hdiv]
    have h5 : count C 5 = count C 6 + 2 * k := by omega
    rw [h5]
    omega
end N4Code
