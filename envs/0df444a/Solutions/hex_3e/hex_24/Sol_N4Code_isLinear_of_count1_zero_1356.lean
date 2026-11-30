-- Prove2me | solution 1 for N4Code.isLinear_of_count1_zero_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:02.984701+00:00
-- url     : https://prove2.me/submissions/6e158397-3bf5-489f-8f04-517266ce6fab

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : totalCounts C {1,3,5,6} = n) (h1 : count C 1 = 0)
    (h2pos : (count C 3 > 0 ∧ count C 5 > 0) ∨ (count C 3 > 0 ∧ count C 6 > 0) ∨
      (count C 5 > 0 ∧ count C 6 > 0)) :
    IsLinear C := by
  constructor
  · intro t
    have hm := colVal_mem_of_totalCounts C ({1,3,5,6} : Finset ℕ) h t
    simp [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hv1 | hv3 | hv5 | hv6
    · exfalso
      have hge : 1 ≤ count C 1 := count_pos_of_colVal C t hv1
      omega
    · right; left; exact hv3
    · right; right; left; exact hv5
    · right; right; right; exact hv6
  · exact h2pos
end N4Code
