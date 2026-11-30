-- Prove2me | solution 1 for N4Code.n3_classIII_136
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:48.755049+00:00
-- url     : https://prove2.me/submissions/c55c5b10-d05a-478f-9557-6106e566b407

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
theorem _root_.solution (C : Code 3) (h1 : count C 1 = 1) (h3 : count C 3 = 1) (h6 : count C 6 = 1)
    (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    ClassIII C := by
  have h5z : count C 5 = 0 := by
    have htot : totalCounts C ({1, 3, 5, 6} : Finset ℕ) = 3 := by
      unfold totalCounts count
      rw [Finset.sum_comm]
      calc
        (∑ t : Fin 3, ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), if colVal (C t) = i then 1 else 0)
            = ∑ t : Fin 3, (1 : ℕ) := by
              apply Finset.sum_congr rfl
              intro t _
              rcases hcols t with hv1 | hv3 | hv5 | hv6
              · simp [hv1]
              · simp [hv3]
              · simp [hv5]
              · simp [hv6]
        _ = 3 := by simp
    unfold totalCounts at htot
    simp [Finset.sum_insert] at htot
    omega
  have h7z : count C 7 = 0 := by
    unfold count
    apply Finset.sum_eq_zero
    intro t _
    rcases hcols t with hv1 | hv3 | hv5 | hv6
    · simp [hv1]
    · simp [hv3]
    · simp [hv5]
    · simp [hv6]
  have htot5 : totalCounts C ({1, 3, 5, 6, 7} : Finset ℕ) = 3 := by
    unfold totalCounts
    simp [Finset.sum_insert, h5z, h7z]
    omega
  exact ⟨htot5, Or.inr ⟨h1, h5z, h7z, ⟨0, by rw [h3]; rfl⟩, ⟨0, by rw [h6]; rfl⟩⟩⟩
end N4Code
