-- Prove2me | solution 1 for N4Code.totalCounts_1356_of_16
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:12.227235+00:00
-- url     : https://prove2.me/submissions/26525fcf-e259-4f9f-9917-c6fe05dbb5a7

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (hc2 : count C 2 = 0) (hc4 : count C 4 = 0) :
    totalCounts C {1,3,5,6} = n := by
  simp [totalCounts, Finset.sum_insert] at h ⊢
  omega
end N4Code
