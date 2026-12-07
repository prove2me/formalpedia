-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_3506438144_to_3883925504
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:46.118353+00:00
-- url     : https://prove2.me/submissions/cc1efd0d-fb96-4a9c-b17a-49335ebd3133

import Theorems.hex_90.hex_e6.Thm_syracuse_descent_coprime_to_six_3506438144_to_3519021056
import Theorems.hex_b9.hex_89.Thm_syracuse_descent_coprime_to_six_3519021056_to_3531603968
import Theorems.hex_de.hex_e1.Thm_syracuse_descent_coprime_to_six_3531603968_to_3544186880
import Theorems.hex_c4.hex_58.Thm_syracuse_descent_coprime_to_six_3544186880_to_3556769792
import Theorems.hex_1a.hex_d6.Thm_syracuse_descent_coprime_to_six_3556769792_to_3569352704
import Theorems.hex_19.hex_b5.Thm_syracuse_descent_coprime_to_six_3569352704_to_3581935616
import Theorems.hex_63.hex_c5.Thm_syracuse_descent_coprime_to_six_3581935616_to_3594518528
import Theorems.hex_7c.hex_f7.Thm_syracuse_descent_coprime_to_six_3594518528_to_3607101440
import Theorems.hex_6f.hex_ec.Thm_syracuse_descent_coprime_to_six_3607101440_to_3619684352
import Theorems.hex_ab.hex_c2.Thm_syracuse_descent_coprime_to_six_3619684352_to_3632267264
import Theorems.hex_25.hex_f9.Thm_syracuse_descent_coprime_to_six_3632267264_to_3644850176
import Theorems.hex_ed.hex_69.Thm_syracuse_descent_coprime_to_six_3644850176_to_3657433088
import Theorems.hex_69.hex_13.Thm_syracuse_descent_coprime_to_six_3657433088_to_3670016000
import Theorems.hex_2b.hex_af.Thm_syracuse_descent_coprime_to_six_3670016000_to_3682598912
import Theorems.hex_29.hex_17.Thm_syracuse_descent_coprime_to_six_3682598912_to_3695181824
import Theorems.hex_e6.hex_0a.Thm_syracuse_descent_coprime_to_six_3695181824_to_3707764736
import Theorems.hex_2d.hex_e4.Thm_syracuse_descent_coprime_to_six_3707764736_to_3720347648
import Theorems.hex_97.hex_a9.Thm_syracuse_descent_coprime_to_six_3720347648_to_3732930560
import Theorems.hex_66.hex_c9.Thm_syracuse_descent_coprime_to_six_3732930560_to_3745513472
import Theorems.hex_e5.hex_63.Thm_syracuse_descent_coprime_to_six_3745513472_to_3758096384
import Theorems.hex_9d.hex_88.Thm_syracuse_descent_coprime_to_six_3758096384_to_3770679296
import Theorems.hex_90.hex_a9.Thm_syracuse_descent_coprime_to_six_3770679296_to_3783262208
import Theorems.hex_8f.hex_ca.Thm_syracuse_descent_coprime_to_six_3783262208_to_3795845120
import Theorems.hex_3b.hex_32.Thm_syracuse_descent_coprime_to_six_3795845120_to_3808428032
import Theorems.hex_3f.hex_82.Thm_syracuse_descent_coprime_to_six_3808428032_to_3821010944
import Theorems.hex_12.hex_9e.Thm_syracuse_descent_coprime_to_six_3821010944_to_3833593856
import Theorems.hex_e5.hex_3f.Thm_syracuse_descent_coprime_to_six_3833593856_to_3846176768
import Theorems.hex_76.hex_50.Thm_syracuse_descent_coprime_to_six_3846176768_to_3858759680
import Theorems.hex_34.hex_82.Thm_syracuse_descent_coprime_to_six_3858759680_to_3871342592
import Theorems.hex_48.hex_3f.Thm_syracuse_descent_coprime_to_six_3871342592_to_3883925504

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [3506438144, 3883925504); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 3506438144 ≤ n) (hu : n < 3883925504) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 3695181824
  · by_cases hBand2 : n < 3594518528
    · by_cases hBand3 : n < 3544186880
      · by_cases hBand4 : n < 3519021056
        · exact syracuse_descent_coprime_to_six_3506438144_to_3519021056 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3531603968
          · exact syracuse_descent_coprime_to_six_3519021056_to_3531603968 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3531603968_to_3544186880 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3569352704
        · by_cases hBand5 : n < 3556769792
          · exact syracuse_descent_coprime_to_six_3544186880_to_3556769792 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3556769792_to_3569352704 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3581935616
          · exact syracuse_descent_coprime_to_six_3569352704_to_3581935616 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3581935616_to_3594518528 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 3644850176
      · by_cases hBand4 : n < 3619684352
        · by_cases hBand5 : n < 3607101440
          · exact syracuse_descent_coprime_to_six_3594518528_to_3607101440 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3607101440_to_3619684352 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3632267264
          · exact syracuse_descent_coprime_to_six_3619684352_to_3632267264 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3632267264_to_3644850176 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3670016000
        · by_cases hBand5 : n < 3657433088
          · exact syracuse_descent_coprime_to_six_3644850176_to_3657433088 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3657433088_to_3670016000 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3682598912
          · exact syracuse_descent_coprime_to_six_3670016000_to_3682598912 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3682598912_to_3695181824 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 3783262208
    · by_cases hBand3 : n < 3732930560
      · by_cases hBand4 : n < 3707764736
        · exact syracuse_descent_coprime_to_six_3695181824_to_3707764736 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3720347648
          · exact syracuse_descent_coprime_to_six_3707764736_to_3720347648 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3720347648_to_3732930560 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3758096384
        · by_cases hBand5 : n < 3745513472
          · exact syracuse_descent_coprime_to_six_3732930560_to_3745513472 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3745513472_to_3758096384 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3770679296
          · exact syracuse_descent_coprime_to_six_3758096384_to_3770679296 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3770679296_to_3783262208 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 3833593856
      · by_cases hBand4 : n < 3808428032
        · by_cases hBand5 : n < 3795845120
          · exact syracuse_descent_coprime_to_six_3783262208_to_3795845120 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3795845120_to_3808428032 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3821010944
          · exact syracuse_descent_coprime_to_six_3808428032_to_3821010944 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3821010944_to_3833593856 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 3858759680
        · by_cases hBand5 : n < 3846176768
          · exact syracuse_descent_coprime_to_six_3833593856_to_3846176768 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3846176768_to_3858759680 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 3871342592
          · exact syracuse_descent_coprime_to_six_3858759680_to_3871342592 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_3871342592_to_3883925504 n (by omega) (by omega) ho h3
