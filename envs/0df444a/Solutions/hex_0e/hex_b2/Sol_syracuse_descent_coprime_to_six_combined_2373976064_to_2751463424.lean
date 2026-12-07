-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_2373976064_to_2751463424
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:33.598258+00:00
-- url     : https://prove2.me/submissions/3c4f9adc-806d-468d-85fa-d26e811df83c

import Theorems.hex_eb.hex_43.Thm_syracuse_descent_coprime_to_six_2373976064_to_2386558976
import Theorems.hex_fa.hex_63.Thm_syracuse_descent_coprime_to_six_2386558976_to_2399141888
import Theorems.hex_ba.hex_dd.Thm_syracuse_descent_coprime_to_six_2399141888_to_2411724800
import Theorems.hex_cb.hex_ed.Thm_syracuse_descent_coprime_to_six_2411724800_to_2424307712
import Theorems.hex_0c.hex_b8.Thm_syracuse_descent_coprime_to_six_2424307712_to_2436890624
import Theorems.hex_65.hex_ff.Thm_syracuse_descent_coprime_to_six_2436890624_to_2449473536
import Theorems.hex_f1.hex_5f.Thm_syracuse_descent_coprime_to_six_2449473536_to_2462056448
import Theorems.hex_64.hex_57.Thm_syracuse_descent_coprime_to_six_2462056448_to_2474639360
import Theorems.hex_f8.hex_20.Thm_syracuse_descent_coprime_to_six_2474639360_to_2487222272
import Theorems.hex_a1.hex_72.Thm_syracuse_descent_coprime_to_six_2487222272_to_2499805184
import Theorems.hex_ec.hex_e4.Thm_syracuse_descent_coprime_to_six_2499805184_to_2512388096
import Theorems.hex_d9.hex_fd.Thm_syracuse_descent_coprime_to_six_2512388096_to_2524971008
import Theorems.hex_94.hex_78.Thm_syracuse_descent_coprime_to_six_2524971008_to_2537553920
import Theorems.hex_00.hex_92.Thm_syracuse_descent_coprime_to_six_2537553920_to_2550136832
import Theorems.hex_75.hex_13.Thm_syracuse_descent_coprime_to_six_2550136832_to_2562719744
import Theorems.hex_bf.hex_99.Thm_syracuse_descent_coprime_to_six_2562719744_to_2575302656
import Theorems.hex_54.hex_92.Thm_syracuse_descent_coprime_to_six_2575302656_to_2587885568
import Theorems.hex_36.hex_13.Thm_syracuse_descent_coprime_to_six_2587885568_to_2600468480
import Theorems.hex_50.hex_ce.Thm_syracuse_descent_coprime_to_six_2600468480_to_2613051392
import Theorems.hex_9a.hex_68.Thm_syracuse_descent_coprime_to_six_2613051392_to_2625634304
import Theorems.hex_22.hex_b7.Thm_syracuse_descent_coprime_to_six_2625634304_to_2638217216
import Theorems.hex_79.hex_20.Thm_syracuse_descent_coprime_to_six_2638217216_to_2650800128
import Theorems.hex_3f.hex_d8.Thm_syracuse_descent_coprime_to_six_2650800128_to_2663383040
import Theorems.hex_ad.hex_04.Thm_syracuse_descent_coprime_to_six_2663383040_to_2675965952
import Theorems.hex_0d.hex_27.Thm_syracuse_descent_coprime_to_six_2675965952_to_2688548864
import Theorems.hex_6f.hex_df.Thm_syracuse_descent_coprime_to_six_2688548864_to_2701131776
import Theorems.hex_a0.hex_20.Thm_syracuse_descent_coprime_to_six_2701131776_to_2713714688
import Theorems.hex_7f.hex_e8.Thm_syracuse_descent_coprime_to_six_2713714688_to_2726297600
import Theorems.hex_1d.hex_98.Thm_syracuse_descent_coprime_to_six_2726297600_to_2738880512
import Theorems.hex_79.hex_db.Thm_syracuse_descent_coprime_to_six_2738880512_to_2751463424

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [2373976064, 2751463424); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 2373976064 ≤ n) (hu : n < 2751463424) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 2562719744
  · by_cases hBand2 : n < 2462056448
    · by_cases hBand3 : n < 2411724800
      · by_cases hBand4 : n < 2386558976
        · exact syracuse_descent_coprime_to_six_2373976064_to_2386558976 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2399141888
          · exact syracuse_descent_coprime_to_six_2386558976_to_2399141888 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2399141888_to_2411724800 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2436890624
        · by_cases hBand5 : n < 2424307712
          · exact syracuse_descent_coprime_to_six_2411724800_to_2424307712 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2424307712_to_2436890624 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2449473536
          · exact syracuse_descent_coprime_to_six_2436890624_to_2449473536 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2449473536_to_2462056448 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 2512388096
      · by_cases hBand4 : n < 2487222272
        · by_cases hBand5 : n < 2474639360
          · exact syracuse_descent_coprime_to_six_2462056448_to_2474639360 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2474639360_to_2487222272 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2499805184
          · exact syracuse_descent_coprime_to_six_2487222272_to_2499805184 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2499805184_to_2512388096 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2537553920
        · by_cases hBand5 : n < 2524971008
          · exact syracuse_descent_coprime_to_six_2512388096_to_2524971008 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2524971008_to_2537553920 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2550136832
          · exact syracuse_descent_coprime_to_six_2537553920_to_2550136832 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2550136832_to_2562719744 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 2650800128
    · by_cases hBand3 : n < 2600468480
      · by_cases hBand4 : n < 2575302656
        · exact syracuse_descent_coprime_to_six_2562719744_to_2575302656 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2587885568
          · exact syracuse_descent_coprime_to_six_2575302656_to_2587885568 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2587885568_to_2600468480 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2625634304
        · by_cases hBand5 : n < 2613051392
          · exact syracuse_descent_coprime_to_six_2600468480_to_2613051392 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2613051392_to_2625634304 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2638217216
          · exact syracuse_descent_coprime_to_six_2625634304_to_2638217216 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2638217216_to_2650800128 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 2701131776
      · by_cases hBand4 : n < 2675965952
        · by_cases hBand5 : n < 2663383040
          · exact syracuse_descent_coprime_to_six_2650800128_to_2663383040 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2663383040_to_2675965952 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2688548864
          · exact syracuse_descent_coprime_to_six_2675965952_to_2688548864 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2688548864_to_2701131776 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2726297600
        · by_cases hBand5 : n < 2713714688
          · exact syracuse_descent_coprime_to_six_2701131776_to_2713714688 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2713714688_to_2726297600 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2738880512
          · exact syracuse_descent_coprime_to_six_2726297600_to_2738880512 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2738880512_to_2751463424 n (by omega) (by omega) ho h3
