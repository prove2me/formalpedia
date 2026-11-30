-- Prove2me | solution 1 for relu_ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:29:14.643188+00:00
-- url     : https://prove2.me/submissions/5a8bf38c-038b-4a18-a707-87821bc808fc

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_17.hex_81.Thm_relu_zero
import Theorems.hex_ac.hex_79.Thm_proj_relu
import Theorems.hex_5c.hex_1e.Thm_relu_proj

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (b : Real) :
  ((relu '' (Set.Ioi b) = Set.Ioi (relu b)) ∨
  (relu '' (Set.Ioi b) = univ)) := by
  by_cases hb : b > 0
  · left
    ext z
    simp only [mem_image, mem_Ioi]
    apply Iff.intro
    · intro ⟨ x, ⟨ hbx, hxz ⟩ ⟩
      rw [←hxz]
      apply NNReal.coe_lt_coe.mp
      rw [proj_relu, proj_relu]
      linarith
      linarith
      linarith
    · intro hbz
      use z.1
      apply And.intro
      · simp only [NNReal.val_eq_coe]
        refine (Real.toNNReal_lt_iff_lt_coe ?_).mp hbz
        linarith
      · apply relu_proj
  · by_cases hb' : b = 0
    · left
      rw [hb']
      ext z
      simp only [mem_image, mem_Ioi]
      apply Iff.intro
      · intro ⟨ x, ⟨ hbx, hxz ⟩ ⟩
        rw [relu_zero]
        rw [←hxz]
        apply NNReal.coe_pos.mp
        rw [proj_relu]
        assumption
        assumption
      · intro hz
        use z.1
        apply And.intro
        rw [relu_zero] at hz
        exact hz
        apply relu_proj
    · right
      ext z
      simp only [mem_image, mem_Ioi, mem_univ, iff_true]
      use z.1
      simp only [NNReal.val_eq_coe]
      apply And.intro
      · have : 0 ≤ NNReal.toReal z := by exact NNReal.zero_le_coe
        have this' : b < 0 := by
          simp only [gt_iff_lt, not_lt] at hb
          exact lt_of_le_of_ne hb hb'
        exact lt_of_le_of_lt' this this'
      · exact relu_proj
