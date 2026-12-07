-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_3883925504_to_4261412864
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:48.901064+00:00
-- url     : https://prove2.me/submissions/5039fccf-804e-4b71-ab4a-dffd36cbaf2b

import Theorems.hex_80.hex_61.Thm_syracuse_descent_coprime_to_six_3883925504_to_3896508416
import Theorems.hex_0f.hex_1c.Thm_syracuse_descent_coprime_to_six_3896508416_to_3909091328
import Theorems.hex_10.hex_1f.Thm_syracuse_descent_coprime_to_six_3909091328_to_3921674240
import Theorems.hex_a6.hex_ab.Thm_syracuse_descent_coprime_to_six_3921674240_to_3934257152
import Theorems.hex_09.hex_8f.Thm_syracuse_descent_coprime_to_six_3934257152_to_3946840064
import Theorems.hex_1c.hex_5c.Thm_syracuse_descent_coprime_to_six_3946840064_to_3959422976
import Theorems.hex_9b.hex_82.Thm_syracuse_descent_coprime_to_six_3959422976_to_3972005888
import Theorems.hex_04.hex_3d.Thm_syracuse_descent_coprime_to_six_3972005888_to_3984588800
import Theorems.hex_31.hex_81.Thm_syracuse_descent_coprime_to_six_3984588800_to_3997171712
import Theorems.hex_3a.hex_31.Thm_syracuse_descent_coprime_to_six_3997171712_to_4009754624
import Theorems.hex_7a.hex_48.Thm_syracuse_descent_coprime_to_six_4009754624_to_4022337536
import Theorems.hex_fa.hex_cf.Thm_syracuse_descent_coprime_to_six_4022337536_to_4034920448
import Theorems.hex_19.hex_e5.Thm_syracuse_descent_coprime_to_six_4034920448_to_4047503360
import Theorems.hex_e7.hex_4f.Thm_syracuse_descent_coprime_to_six_4047503360_to_4060086272
import Theorems.hex_9b.hex_20.Thm_syracuse_descent_coprime_to_six_4060086272_to_4072669184
import Theorems.hex_e0.hex_08.Thm_syracuse_descent_coprime_to_six_4072669184_to_4085252096
import Theorems.hex_e4.hex_bd.Thm_syracuse_descent_coprime_to_six_4085252096_to_4097835008
import Theorems.hex_b4.hex_c1.Thm_syracuse_descent_coprime_to_six_4097835008_to_4110417920
import Theorems.hex_6b.hex_8e.Thm_syracuse_descent_coprime_to_six_4110417920_to_4123000832
import Theorems.hex_05.hex_82.Thm_syracuse_descent_coprime_to_six_4123000832_to_4135583744
import Theorems.hex_37.hex_e8.Thm_syracuse_descent_coprime_to_six_4135583744_to_4148166656
import Theorems.hex_7a.hex_9b.Thm_syracuse_descent_coprime_to_six_4148166656_to_4160749568
import Theorems.hex_c6.hex_74.Thm_syracuse_descent_coprime_to_six_4160749568_to_4173332480
import Theorems.hex_0e.hex_e2.Thm_syracuse_descent_coprime_to_six_4173332480_to_4185915392
import Theorems.hex_a1.hex_e8.Thm_syracuse_descent_coprime_to_six_4185915392_to_4198498304
import Theorems.hex_56.hex_0b.Thm_syracuse_descent_coprime_to_six_4198498304_to_4211081216
import Theorems.hex_25.hex_ae.Thm_syracuse_descent_coprime_to_six_4211081216_to_4223664128
import Theorems.hex_bc.hex_2e.Thm_syracuse_descent_coprime_to_six_4223664128_to_4236247040
import Theorems.hex_de.hex_08.Thm_syracuse_descent_coprime_to_six_4236247040_to_4248829952
import Theorems.hex_35.hex_18.Thm_syracuse_descent_coprime_to_six_4248829952_to_4261412864

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [3883925504, 4261412864); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 3883925504 ≤ n) (hu : n < 4261412864) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 4072669184
  · by_cases hBand2 : n < 3972005888
    · by_cases hBand3 : n < 3921674240
      · by_cases hBand4 : n < 3896508416
        · exact syracuse_descent_coprime_to_six_3883925504_to_3896508416 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3909091328
          · exact syracuse_descent_coprime_to_six_3896508416_to_3909091328 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3909091328_to_3921674240 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3946840064
        · by_cases hBand5 : n < 3934257152
          · exact syracuse_descent_coprime_to_six_3921674240_to_3934257152 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3934257152_to_3946840064 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3959422976
          · exact syracuse_descent_coprime_to_six_3946840064_to_3959422976 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3959422976_to_3972005888 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 4022337536
      · by_cases hBand4 : n < 3997171712
        · by_cases hBand5 : n < 3984588800
          · exact syracuse_descent_coprime_to_six_3972005888_to_3984588800 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3984588800_to_3997171712 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4009754624
          · exact syracuse_descent_coprime_to_six_3997171712_to_4009754624 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4009754624_to_4022337536 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4047503360
        · by_cases hBand5 : n < 4034920448
          · exact syracuse_descent_coprime_to_six_4022337536_to_4034920448 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4034920448_to_4047503360 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4060086272
          · exact syracuse_descent_coprime_to_six_4047503360_to_4060086272 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4060086272_to_4072669184 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 4160749568
    · by_cases hBand3 : n < 4110417920
      · by_cases hBand4 : n < 4085252096
        · exact syracuse_descent_coprime_to_six_4072669184_to_4085252096 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4097835008
          · exact syracuse_descent_coprime_to_six_4085252096_to_4097835008 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4097835008_to_4110417920 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4135583744
        · by_cases hBand5 : n < 4123000832
          · exact syracuse_descent_coprime_to_six_4110417920_to_4123000832 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4123000832_to_4135583744 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4148166656
          · exact syracuse_descent_coprime_to_six_4135583744_to_4148166656 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4148166656_to_4160749568 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 4211081216
      · by_cases hBand4 : n < 4185915392
        · by_cases hBand5 : n < 4173332480
          · exact syracuse_descent_coprime_to_six_4160749568_to_4173332480 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4173332480_to_4185915392 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4198498304
          · exact syracuse_descent_coprime_to_six_4185915392_to_4198498304 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4198498304_to_4211081216 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4236247040
        · by_cases hBand5 : n < 4223664128
          · exact syracuse_descent_coprime_to_six_4211081216_to_4223664128 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4223664128_to_4236247040 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4248829952
          · exact syracuse_descent_coprime_to_six_4236247040_to_4248829952 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4248829952_to_4261412864 n (by omega) (by omega) ho h3
