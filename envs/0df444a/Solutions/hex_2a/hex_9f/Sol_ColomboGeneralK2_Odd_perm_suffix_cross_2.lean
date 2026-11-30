-- Prove2me | solution 2 for ColomboGeneralK2.Odd.perm_suffix_cross
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:25.695248+00:00
-- url     : https://prove2.me/submissions/bbbbc6c9-8906-48b1-a0a8-ae9ee7a6a4a6

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_41.hex_d1.Thm_ColomboGeneralK2_Odd_perm_prefix_cross
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {k : Nat} (σ : Equiv.Perm (Fin k)) (t : Fin k) :
    ∃ i : Fin k, t ≤ i ∧ σ i ≤ t := by
  obtain ⟨j, hj, hσj⟩ := perm_prefix_cross σ.symm t
  exact ⟨σ.symm j, hσj, by simpa using hj⟩
end ColomboGeneralK2.Odd
