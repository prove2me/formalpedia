-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_4638900224_to_5016387584
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:56.215686+00:00
-- url     : https://prove2.me/submissions/95070273-4b1e-4b35-af2a-055fb5dd9177

import Theorems.hex_4b.hex_ca.Thm_syracuse_descent_coprime_to_six_4638900224_to_4651483136
import Theorems.hex_0b.hex_cc.Thm_syracuse_descent_coprime_to_six_4651483136_to_4664066048
import Theorems.hex_38.hex_77.Thm_syracuse_descent_coprime_to_six_4664066048_to_4676648960
import Theorems.hex_f1.hex_39.Thm_syracuse_descent_coprime_to_six_4676648960_to_4689231872
import Theorems.hex_42.hex_88.Thm_syracuse_descent_coprime_to_six_4689231872_to_4701814784
import Theorems.hex_cd.hex_c0.Thm_syracuse_descent_coprime_to_six_4701814784_to_4714397696
import Theorems.hex_cb.hex_6b.Thm_syracuse_descent_coprime_to_six_4714397696_to_4726980608
import Theorems.hex_3c.hex_1e.Thm_syracuse_descent_coprime_to_six_4726980608_to_4739563520
import Theorems.hex_fe.hex_ef.Thm_syracuse_descent_coprime_to_six_4739563520_to_4752146432
import Theorems.hex_55.hex_fc.Thm_syracuse_descent_coprime_to_six_4752146432_to_4764729344
import Theorems.hex_99.hex_1b.Thm_syracuse_descent_coprime_to_six_4764729344_to_4777312256
import Theorems.hex_32.hex_23.Thm_syracuse_descent_coprime_to_six_4777312256_to_4789895168
import Theorems.hex_9d.hex_94.Thm_syracuse_descent_coprime_to_six_4789895168_to_4802478080
import Theorems.hex_47.hex_af.Thm_syracuse_descent_coprime_to_six_4802478080_to_4815060992
import Theorems.hex_24.hex_b2.Thm_syracuse_descent_coprime_to_six_4815060992_to_4827643904
import Theorems.hex_2d.hex_73.Thm_syracuse_descent_coprime_to_six_4827643904_to_4840226816
import Theorems.hex_1a.hex_d4.Thm_syracuse_descent_coprime_to_six_4840226816_to_4852809728
import Theorems.hex_4f.hex_3b.Thm_syracuse_descent_coprime_to_six_4852809728_to_4865392640
import Theorems.hex_9c.hex_7e.Thm_syracuse_descent_coprime_to_six_4865392640_to_4877975552
import Theorems.hex_49.hex_2f.Thm_syracuse_descent_coprime_to_six_4877975552_to_4890558464
import Theorems.hex_4a.hex_92.Thm_syracuse_descent_coprime_to_six_4890558464_to_4903141376
import Theorems.hex_71.hex_bd.Thm_syracuse_descent_coprime_to_six_4903141376_to_4915724288
import Theorems.hex_53.hex_d9.Thm_syracuse_descent_coprime_to_six_4915724288_to_4928307200
import Theorems.hex_6c.hex_1d.Thm_syracuse_descent_coprime_to_six_4928307200_to_4940890112
import Theorems.hex_24.hex_f7.Thm_syracuse_descent_coprime_to_six_4940890112_to_4953473024
import Theorems.hex_a3.hex_15.Thm_syracuse_descent_coprime_to_six_4953473024_to_4966055936
import Theorems.hex_7d.hex_8a.Thm_syracuse_descent_coprime_to_six_4966055936_to_4978638848
import Theorems.hex_5d.hex_b2.Thm_syracuse_descent_coprime_to_six_4978638848_to_4991221760
import Theorems.hex_79.hex_7e.Thm_syracuse_descent_coprime_to_six_4991221760_to_5003804672
import Theorems.hex_7c.hex_be.Thm_syracuse_descent_coprime_to_six_5003804672_to_5016387584

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [4638900224, 5016387584); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 4638900224 ≤ n) (hu : n < 5016387584) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 4827643904
  · by_cases hBand2 : n < 4726980608
    · by_cases hBand3 : n < 4676648960
      · by_cases hBand4 : n < 4651483136
        · exact syracuse_descent_coprime_to_six_4638900224_to_4651483136 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4664066048
          · exact syracuse_descent_coprime_to_six_4651483136_to_4664066048 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4664066048_to_4676648960 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4701814784
        · by_cases hBand5 : n < 4689231872
          · exact syracuse_descent_coprime_to_six_4676648960_to_4689231872 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4689231872_to_4701814784 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4714397696
          · exact syracuse_descent_coprime_to_six_4701814784_to_4714397696 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4714397696_to_4726980608 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 4777312256
      · by_cases hBand4 : n < 4752146432
        · by_cases hBand5 : n < 4739563520
          · exact syracuse_descent_coprime_to_six_4726980608_to_4739563520 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4739563520_to_4752146432 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4764729344
          · exact syracuse_descent_coprime_to_six_4752146432_to_4764729344 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4764729344_to_4777312256 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4802478080
        · by_cases hBand5 : n < 4789895168
          · exact syracuse_descent_coprime_to_six_4777312256_to_4789895168 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4789895168_to_4802478080 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4815060992
          · exact syracuse_descent_coprime_to_six_4802478080_to_4815060992 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4815060992_to_4827643904 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 4915724288
    · by_cases hBand3 : n < 4865392640
      · by_cases hBand4 : n < 4840226816
        · exact syracuse_descent_coprime_to_six_4827643904_to_4840226816 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4852809728
          · exact syracuse_descent_coprime_to_six_4840226816_to_4852809728 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4852809728_to_4865392640 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4890558464
        · by_cases hBand5 : n < 4877975552
          · exact syracuse_descent_coprime_to_six_4865392640_to_4877975552 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4877975552_to_4890558464 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4903141376
          · exact syracuse_descent_coprime_to_six_4890558464_to_4903141376 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4903141376_to_4915724288 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 4966055936
      · by_cases hBand4 : n < 4940890112
        · by_cases hBand5 : n < 4928307200
          · exact syracuse_descent_coprime_to_six_4915724288_to_4928307200 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4928307200_to_4940890112 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 4953473024
          · exact syracuse_descent_coprime_to_six_4940890112_to_4953473024 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4953473024_to_4966055936 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 4991221760
        · by_cases hBand5 : n < 4978638848
          · exact syracuse_descent_coprime_to_six_4966055936_to_4978638848 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_4978638848_to_4991221760 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5003804672
          · exact syracuse_descent_coprime_to_six_4991221760_to_5003804672 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5003804672_to_5016387584 n (by omega) (by omega) ho h3
