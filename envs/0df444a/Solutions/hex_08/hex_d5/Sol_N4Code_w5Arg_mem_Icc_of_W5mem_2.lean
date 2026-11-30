-- Prove2me | solution 2 for N4Code.w5Arg_mem_Icc_of_W5mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:13.738531+00:00
-- url     : https://prove2.me/submissions/efe46d7e-16a2-4b65-95be-f21de1dc092c

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d w3 w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6)) (h35 : count C 3 ≤ count C 5)
    (hw3 : w3 ≤ count C 3) (hW5 : W5mem C d w3 w6) :
    w5Arg C w6 ∈ Finset.Icc 0 (count C 5) := by
  rcases hW5 with ⟨hsum36, hdiff36, _hth, _hw3', _hw6'⟩
  unfold w5Arg
  by_cases h56 : count C 5 ≤ count C 6
  · have hsub_even : Even (count C 6 - count C 5) := (Nat.even_sub h56).2 hpar35.symm
    rcases hsub_even with ⟨k, hk⟩
    have hk2 : count C 6 - count C 5 = 2 * k := by omega
    have h6 : count C 6 = count C 5 + 2 * k := by omega
    have hdiv : (count C 6 - count C 5) / 2 = k := by
      rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
    rw [if_pos h56, hdiv]
    simp [Finset.mem_Icc]
    omega
  · have hsub_even : Even (count C 5 - count C 6) :=
      (Nat.even_sub (le_of_lt (lt_of_not_ge h56))).2 hpar35
    rcases hsub_even with ⟨k, hk⟩
    have hk2 : count C 5 - count C 6 = 2 * k := by omega
    have h5 : count C 5 = count C 6 + 2 * k := by omega
    have hdiv : (count C 5 - count C 6) / 2 = k := by
      rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
    rw [if_neg h56, hdiv]
    simp [Finset.mem_Icc]
    omega
end N4Code
