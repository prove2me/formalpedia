-- Prove2me | solution 1 for relu_iio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:28:52.285168+00:00
-- url     : https://prove2.me/submissions/562e70f9-76a2-4816-b942-dbef6176707f

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_3f.hex_08.Thm_P2M_proj_relu__663cbd470f6b
import Theorems.hex_5c.hex_1e.Thm_relu_proj

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (b : Real) :
  ((relu '' (Set.Iio b) = Set.Ico 0 (relu b)) ∨
  (relu '' (Set.Iio b) = { 0 })) := by
    by_cases hb : b > 0
    · left
      ext z
      simp only [mem_image, mem_Iio, mem_Ico, zero_le, true_and]
      apply Iff.intro
      · intro ⟨ x, ⟨  hxb, hxz ⟩ ⟩
        rw [←hxz]
        simp only [gt_iff_lt]
        dsimp [relu]
        apply NNReal.coe_lt_coe.mp
        simp only [NNReal.coe_mk, lt_sup_iff, sup_lt_iff, lt_self_iff_false, and_false, or_false]
        apply And.intro
        · assumption
        · assumption
      · intro hzb
        use z.1
        apply And.intro
        · exact Nonneg.toNonneg_lt.mp hzb
        · have : z ≥ 0 := by exact zero_le
          simp only [NNReal.val_eq_coe]
          exact relu_proj
    · right
      ext z
      simp only [mem_image, mem_Iio, mem_singleton_iff]
      apply Iff.intro
      · intro ⟨ x, ⟨ hxb, hxz ⟩ ⟩
        have : x ≤ 0 := by linarith
        have hn := proj_relu' this
        rw [hxz] at hn
        exact NNReal.coe_eq_zero.mp hn
      · intro hz
        use b - 1
        simp only [sub_lt_self_iff, zero_lt_one, true_and]
        have : b - 1 ≤ 0 := by linarith
        have hn := proj_relu' this
        rw [hz]
        simp only [NNReal.coe_eq_zero] at hn
        assumption
