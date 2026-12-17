-- Prove2me | solution 1 for BKMultiUnit.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:59:17.283964+00:00
-- url     : https://prove2.me/submissions/caddb4ab-fd96-446a-b41b-077f7eb08077

import Theorems.hex_eb.hex_b2.Thm_BKMultiUnit_proposition_4_1

open BKMultiUnit

theorem solution (n : ℕ) :
    compComplexity n n (lambdaRegClass 0) 1 = compComplexity n n texpClass 1 := by
  simpa [worstClass] using proposition_4_1 0 (by constructor <;> norm_num) n n le_rfl 1 (by constructor <;> norm_num)
