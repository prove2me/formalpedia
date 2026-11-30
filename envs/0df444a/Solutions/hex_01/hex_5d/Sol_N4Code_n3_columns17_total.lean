-- Prove2me | solution 1 for N4Code.n3_columns17_total
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:37:42.672651+00:00
-- url     : https://prove2.me/submissions/02dca785-9128-45e9-9325-1858f50ada69

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    totalCounts C ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) = 3 := by
  unfold totalCounts count
  rw [Finset.sum_comm]
  calc
    (∑ t : Fin 3, ∑ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), if colVal (C t) = i then 1 else 0)
        = ∑ t : Fin 3, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro u _
          rcases hcols u with ⟨hge, hle⟩
          interval_cases colVal (C u) <;> simp
    _ = 3 := by simp
end N4Code
