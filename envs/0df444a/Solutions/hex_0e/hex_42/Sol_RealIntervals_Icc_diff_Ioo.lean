-- Prove2me | solution 1 for RealIntervals.Icc_diff_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:33:27.22208+00:00
-- url     : https://prove2.me/submissions/22ed56e3-7359-4131-9aa2-52ebec54732f

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_a2.hex_07.Thm_RealIntervals_interior_BoundedInterval
attribute [local simp] RealIntervals.interior_BoundedInterval

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {a b : ℝ} (lt : a < b) : (Icc a b) \ (Ioo a b) = {a, b} := by
  apply Subset.antisymm
  . rw [← Icc_sdiff_both]
    exact sdiff_sdiff_le
  . rintro x (xleft | xright)
    . rw [mem_sdiff, mem_Icc, mem_Ioo, not_and]
      exact ⟨⟨by linarith, by linarith⟩, (by intro _; linarith)⟩
    . simp only [mem_singleton_iff] at xright
      rw [xright]
      simp only [mem_sdiff, mem_Icc, le_refl, and_true, mem_Ioo, lt_self_iff_false, and_false,
        not_false_eq_true]
      exact LT.lt.le lt
end RealIntervals
