-- Prove2me | solution 1 for ColomboGeneralK2.Odd.perm_prefix_cross
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:19:23.944619+00:00
-- url     : https://prove2.me/submissions/fb826ec7-77c1-4934-9938-7701b3cb53cc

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
theorem _root_.solution {k : Nat} (σ : Equiv.Perm (Fin k)) (t : Fin k) :
    ∃ i : Fin k, i ≤ t ∧ t ≤ σ i := by
  by_contra h
  have hcross (i : Fin k) (hi : i ≤ t) : σ i < t := by
    exact lt_of_not_ge (fun hti ↦ h ⟨i, hi, hti⟩)
  have hsub : (Finset.Iic t).image σ ⊆ Finset.Iio t := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    simpa only [Finset.mem_Iio] using
      hcross i (by simpa only [Finset.mem_Iic] using hi)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic, Fin.card_Iio] at hcard
  exact (Nat.not_succ_le_self (t : Nat)) hcard
end ColomboGeneralK2.Odd
