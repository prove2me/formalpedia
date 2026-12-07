-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_5016387584_to_5393874944
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:42:03.161972+00:00
-- url     : https://prove2.me/submissions/e591aa38-40c1-416a-a976-0e65479c6dd9

import Theorems.hex_64.hex_43.Thm_syracuse_descent_coprime_to_six_5016387584_to_5028970496
import Theorems.hex_7a.hex_2e.Thm_syracuse_descent_coprime_to_six_5028970496_to_5041553408
import Theorems.hex_6e.hex_ac.Thm_syracuse_descent_coprime_to_six_5041553408_to_5054136320
import Theorems.hex_87.hex_ae.Thm_syracuse_descent_coprime_to_six_5054136320_to_5066719232
import Theorems.hex_e5.hex_88.Thm_syracuse_descent_coprime_to_six_5066719232_to_5079302144
import Theorems.hex_5f.hex_ae.Thm_syracuse_descent_coprime_to_six_5079302144_to_5091885056
import Theorems.hex_8d.hex_cd.Thm_syracuse_descent_coprime_to_six_5091885056_to_5104467968
import Theorems.hex_a6.hex_4e.Thm_syracuse_descent_coprime_to_six_5104467968_to_5117050880
import Theorems.hex_82.hex_95.Thm_syracuse_descent_coprime_to_six_5117050880_to_5129633792
import Theorems.hex_8d.hex_9f.Thm_syracuse_descent_coprime_to_six_5129633792_to_5142216704
import Theorems.hex_94.hex_34.Thm_syracuse_descent_coprime_to_six_5142216704_to_5154799616
import Theorems.hex_7f.hex_5e.Thm_syracuse_descent_coprime_to_six_5154799616_to_5167382528
import Theorems.hex_df.hex_2c.Thm_syracuse_descent_coprime_to_six_5167382528_to_5179965440
import Theorems.hex_92.hex_61.Thm_syracuse_descent_coprime_to_six_5179965440_to_5192548352
import Theorems.hex_f8.hex_55.Thm_syracuse_descent_coprime_to_six_5192548352_to_5205131264
import Theorems.hex_c3.hex_5c.Thm_syracuse_descent_coprime_to_six_5205131264_to_5217714176
import Theorems.hex_23.hex_d9.Thm_syracuse_descent_coprime_to_six_5217714176_to_5230297088
import Theorems.hex_e6.hex_ff.Thm_syracuse_descent_coprime_to_six_5230297088_to_5242880000
import Theorems.hex_c6.hex_d6.Thm_syracuse_descent_coprime_to_six_5242880000_to_5255462912
import Theorems.hex_8b.hex_3d.Thm_syracuse_descent_coprime_to_six_5255462912_to_5268045824
import Theorems.hex_3f.hex_ea.Thm_syracuse_descent_coprime_to_six_5268045824_to_5280628736
import Theorems.hex_25.hex_c2.Thm_syracuse_descent_coprime_to_six_5280628736_to_5293211648
import Theorems.hex_03.hex_d2.Thm_syracuse_descent_coprime_to_six_5293211648_to_5305794560
import Theorems.hex_e8.hex_da.Thm_syracuse_descent_coprime_to_six_5305794560_to_5318377472
import Theorems.hex_58.hex_f7.Thm_syracuse_descent_coprime_to_six_5318377472_to_5330960384
import Theorems.hex_00.hex_8a.Thm_syracuse_descent_coprime_to_six_5330960384_to_5343543296
import Theorems.hex_89.hex_c6.Thm_syracuse_descent_coprime_to_six_5343543296_to_5356126208
import Theorems.hex_c6.hex_5d.Thm_syracuse_descent_coprime_to_six_5356126208_to_5368709120
import Theorems.hex_78.hex_9d.Thm_syracuse_descent_coprime_to_six_5368709120_to_5381292032
import Theorems.hex_69.hex_89.Thm_syracuse_descent_coprime_to_six_5381292032_to_5393874944

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [5016387584, 5393874944); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 5016387584 ≤ n) (hu : n < 5393874944) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 5205131264
  · by_cases hBand2 : n < 5104467968
    · by_cases hBand3 : n < 5054136320
      · by_cases hBand4 : n < 5028970496
        · exact syracuse_descent_coprime_to_six_5016387584_to_5028970496 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5041553408
          · exact syracuse_descent_coprime_to_six_5028970496_to_5041553408 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5041553408_to_5054136320 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5079302144
        · by_cases hBand5 : n < 5066719232
          · exact syracuse_descent_coprime_to_six_5054136320_to_5066719232 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5066719232_to_5079302144 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5091885056
          · exact syracuse_descent_coprime_to_six_5079302144_to_5091885056 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5091885056_to_5104467968 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 5154799616
      · by_cases hBand4 : n < 5129633792
        · by_cases hBand5 : n < 5117050880
          · exact syracuse_descent_coprime_to_six_5104467968_to_5117050880 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5117050880_to_5129633792 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5142216704
          · exact syracuse_descent_coprime_to_six_5129633792_to_5142216704 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5142216704_to_5154799616 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5179965440
        · by_cases hBand5 : n < 5167382528
          · exact syracuse_descent_coprime_to_six_5154799616_to_5167382528 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5167382528_to_5179965440 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5192548352
          · exact syracuse_descent_coprime_to_six_5179965440_to_5192548352 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5192548352_to_5205131264 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 5293211648
    · by_cases hBand3 : n < 5242880000
      · by_cases hBand4 : n < 5217714176
        · exact syracuse_descent_coprime_to_six_5205131264_to_5217714176 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5230297088
          · exact syracuse_descent_coprime_to_six_5217714176_to_5230297088 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5230297088_to_5242880000 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5268045824
        · by_cases hBand5 : n < 5255462912
          · exact syracuse_descent_coprime_to_six_5242880000_to_5255462912 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5255462912_to_5268045824 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5280628736
          · exact syracuse_descent_coprime_to_six_5268045824_to_5280628736 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5280628736_to_5293211648 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 5343543296
      · by_cases hBand4 : n < 5318377472
        · by_cases hBand5 : n < 5305794560
          · exact syracuse_descent_coprime_to_six_5293211648_to_5305794560 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5305794560_to_5318377472 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5330960384
          · exact syracuse_descent_coprime_to_six_5318377472_to_5330960384 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5330960384_to_5343543296 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5368709120
        · by_cases hBand5 : n < 5356126208
          · exact syracuse_descent_coprime_to_six_5343543296_to_5356126208 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5356126208_to_5368709120 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5381292032
          · exact syracuse_descent_coprime_to_six_5368709120_to_5381292032 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5381292032_to_5393874944 n (by omega) (by omega) ho h3
