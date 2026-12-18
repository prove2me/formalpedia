-- Prove2me | solution 1 for PriorAgnosticAgg.double_counting_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:24:56.700177+00:00
-- url     : https://prove2.me/submissions/27917b1c-94f2-4a7f-b551-056c11426fe3

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg

theorem double_counting_example :
    fAlpha 1 (8/9) (8/9) = 64/65 ∧ fAlphaGamma 1 1 (4/5) (8/9) (8/9) = 16/17 := by
  constructor
  · unfold fAlpha
    rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
    simp only [Real.rpow_one]; norm_num
  · unfold fAlphaGamma
    rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
      if_neg (by norm_num)]
    simp only [Real.rpow_one]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    fAlpha 1 (8/9) (8/9) = 64/65 ∧ fAlphaGamma 1 1 (4/5) (8/9) (8/9) = 16/17 :=
  double_counting_example
