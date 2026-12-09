-- Prove2me | solution 1 for YM199.thm5_wv16_three_shell_conservation_and_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:23:40.568341+00:00
-- url     : https://prove2.me/submissions/7ccfc10e-6e26-43ee-8c0a-446e09675109

import Theorems.hex_74.hex_89.Thm_YM199_lt_of_add_witness

open YM199

theorem solution :
    (8 + 112 = 120) /\
    (4 + 28 = 32) /\
    (4 + 28 + 56 = 88) /\
    (32 + 88 = 120) /\
    (681 + 235 + 82 < 1000) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (lt_of_add_witness 1 rfl))))
