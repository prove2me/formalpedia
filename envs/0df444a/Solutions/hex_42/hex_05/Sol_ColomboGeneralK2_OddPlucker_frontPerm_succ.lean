-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.frontPerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:34:43.961359+00:00
-- url     : https://prove2.me/submissions/ceb29cff-8d5b-494f-b006-17c63ecc5b64

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {m : Nat} (p : Fin (m + 1)) (i : Fin m) :
    frontPerm p i.succ = p.succAbove i := by
  change (Fin.cycleRange p).symm i.succ = p.succAbove i
  rw [Equiv.symm_apply_eq]
  by_cases h : i.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rw [Fin.cycleRange_of_lt h]
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
    rfl
  · have hle : p ≤ i.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    exact (Fin.cycleRange_of_gt (lt_of_le_of_lt hle i.castSucc_lt_succ)).symm
end ColomboGeneralK2.OddPlucker
