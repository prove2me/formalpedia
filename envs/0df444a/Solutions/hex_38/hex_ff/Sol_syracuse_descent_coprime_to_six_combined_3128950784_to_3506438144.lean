-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_3128950784_to_3506438144
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:42.535605+00:00
-- url     : https://prove2.me/submissions/e68254cd-7019-49e8-89f0-1a1204a4ee02

import Theorems.hex_1b.hex_23.Thm_syracuse_descent_coprime_to_six_3128950784_to_3141533696
import Theorems.hex_4d.hex_fc.Thm_syracuse_descent_coprime_to_six_3141533696_to_3154116608
import Theorems.hex_02.hex_15.Thm_syracuse_descent_coprime_to_six_3154116608_to_3166699520
import Theorems.hex_24.hex_86.Thm_syracuse_descent_coprime_to_six_3166699520_to_3179282432
import Theorems.hex_68.hex_04.Thm_syracuse_descent_coprime_to_six_3179282432_to_3191865344
import Theorems.hex_cf.hex_88.Thm_syracuse_descent_coprime_to_six_3191865344_to_3204448256
import Theorems.hex_ce.hex_33.Thm_syracuse_descent_coprime_to_six_3204448256_to_3217031168
import Theorems.hex_6a.hex_f0.Thm_syracuse_descent_coprime_to_six_3217031168_to_3229614080
import Theorems.hex_f6.hex_d4.Thm_syracuse_descent_coprime_to_six_3229614080_to_3242196992
import Theorems.hex_a4.hex_75.Thm_syracuse_descent_coprime_to_six_3242196992_to_3254779904
import Theorems.hex_86.hex_fb.Thm_syracuse_descent_coprime_to_six_3254779904_to_3267362816
import Theorems.hex_ca.hex_bd.Thm_syracuse_descent_coprime_to_six_3267362816_to_3279945728
import Theorems.hex_6d.hex_75.Thm_syracuse_descent_coprime_to_six_3279945728_to_3292528640
import Theorems.hex_87.hex_f0.Thm_syracuse_descent_coprime_to_six_3292528640_to_3305111552
import Theorems.hex_5f.hex_cd.Thm_syracuse_descent_coprime_to_six_3305111552_to_3317694464
import Theorems.hex_e5.hex_42.Thm_syracuse_descent_coprime_to_six_3317694464_to_3330277376
import Theorems.hex_e0.hex_5a.Thm_syracuse_descent_coprime_to_six_3330277376_to_3342860288
import Theorems.hex_e6.hex_d3.Thm_syracuse_descent_coprime_to_six_3342860288_to_3355443200
import Theorems.hex_e8.hex_78.Thm_syracuse_descent_coprime_to_six_3355443200_to_3368026112
import Theorems.hex_ca.hex_a8.Thm_syracuse_descent_coprime_to_six_3368026112_to_3380609024
import Theorems.hex_5c.hex_ae.Thm_syracuse_descent_coprime_to_six_3380609024_to_3393191936
import Theorems.hex_80.hex_e6.Thm_syracuse_descent_coprime_to_six_3393191936_to_3405774848
import Theorems.hex_d4.hex_b5.Thm_syracuse_descent_coprime_to_six_3405774848_to_3418357760
import Theorems.hex_a6.hex_f8.Thm_syracuse_descent_coprime_to_six_3418357760_to_3430940672
import Theorems.hex_4b.hex_b9.Thm_syracuse_descent_coprime_to_six_3430940672_to_3443523584
import Theorems.hex_25.hex_f4.Thm_syracuse_descent_coprime_to_six_3443523584_to_3456106496
import Theorems.hex_dc.hex_fe.Thm_syracuse_descent_coprime_to_six_3456106496_to_3468689408
import Theorems.hex_22.hex_86.Thm_syracuse_descent_coprime_to_six_3468689408_to_3481272320
import Theorems.hex_60.hex_25.Thm_syracuse_descent_coprime_to_six_3481272320_to_3493855232
import Theorems.hex_3e.hex_a0.Thm_syracuse_descent_coprime_to_six_3493855232_to_3506438144

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [3128950784, 3506438144); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 3128950784 ≤ n) (hu : n < 3506438144) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 3317694464
  · by_cases hBand2 : n < 3217031168
    · by_cases hBand3 : n < 3166699520
      · by_cases hBand4 : n < 3141533696
        · exact syracuse_descent_coprime_to_six_3128950784_to_3141533696 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3154116608
          · exact syracuse_descent_coprime_to_six_3141533696_to_3154116608 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3154116608_to_3166699520 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3191865344
        · by_cases hBand5 : n < 3179282432
          · exact syracuse_descent_coprime_to_six_3166699520_to_3179282432 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3179282432_to_3191865344 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3204448256
          · exact syracuse_descent_coprime_to_six_3191865344_to_3204448256 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3204448256_to_3217031168 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 3267362816
      · by_cases hBand4 : n < 3242196992
        · by_cases hBand5 : n < 3229614080
          · exact syracuse_descent_coprime_to_six_3217031168_to_3229614080 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3229614080_to_3242196992 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3254779904
          · exact syracuse_descent_coprime_to_six_3242196992_to_3254779904 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3254779904_to_3267362816 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3292528640
        · by_cases hBand5 : n < 3279945728
          · exact syracuse_descent_coprime_to_six_3267362816_to_3279945728 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3279945728_to_3292528640 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3305111552
          · exact syracuse_descent_coprime_to_six_3292528640_to_3305111552 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3305111552_to_3317694464 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 3405774848
    · by_cases hBand3 : n < 3355443200
      · by_cases hBand4 : n < 3330277376
        · exact syracuse_descent_coprime_to_six_3317694464_to_3330277376 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3342860288
          · exact syracuse_descent_coprime_to_six_3330277376_to_3342860288 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3342860288_to_3355443200 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3380609024
        · by_cases hBand5 : n < 3368026112
          · exact syracuse_descent_coprime_to_six_3355443200_to_3368026112 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3368026112_to_3380609024 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3393191936
          · exact syracuse_descent_coprime_to_six_3380609024_to_3393191936 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3393191936_to_3405774848 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 3456106496
      · by_cases hBand4 : n < 3430940672
        · by_cases hBand5 : n < 3418357760
          · exact syracuse_descent_coprime_to_six_3405774848_to_3418357760 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3418357760_to_3430940672 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3443523584
          · exact syracuse_descent_coprime_to_six_3430940672_to_3443523584 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3443523584_to_3456106496 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3481272320
        · by_cases hBand5 : n < 3468689408
          · exact syracuse_descent_coprime_to_six_3456106496_to_3468689408 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3468689408_to_3481272320 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3493855232
          · exact syracuse_descent_coprime_to_six_3481272320_to_3493855232 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3493855232_to_3506438144 n (by omega) (by omega) ho h3
