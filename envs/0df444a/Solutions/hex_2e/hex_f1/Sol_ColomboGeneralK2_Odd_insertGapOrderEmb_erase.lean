-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertGapOrderEmb_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:16.823449+00:00
-- url     : https://prove2.me/submissions/1c4becf7-74fe-474e-bb26-8892c4daa971

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {k n : Nat} (e : Fin (k + 1) ↪o Fin n)
    (i : Fin k) (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    (gapSlot i).succAboveOrderEmb.comp (insertGapOrderEmb e i hgap) = e := by
  ext j
  change (insertGapFun e i hgap ((gapSlot i).succAbove j) : Nat) = (e j : Nat)
  rw [insertGapFun]
  simp
end ColomboGeneralK2.Odd
