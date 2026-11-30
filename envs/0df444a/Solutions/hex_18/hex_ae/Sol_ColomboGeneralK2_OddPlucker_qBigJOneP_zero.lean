-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.qBigJOneP_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:36:16.920137+00:00
-- url     : https://prove2.me/submissions/6827c7a5-2b25-4cdb-a1a3-273224e8528f

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3))
    (hpLast : p < Fin.last (n + 2)) : qBigJOneP p hpLast 0 = 0 := by
  change (Fin.cycleIcc 1 (prefixPos p hpLast)).symm 0 = 0
  rw [Equiv.symm_apply_eq]
  exact (Fin.cycleIcc_of_lt (i := (1 : Fin (n + 2)))
    (j := prefixPos p hpLast) (k := 0) (by simp)).symm
end ColomboGeneralK2.OddPlucker
