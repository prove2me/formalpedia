-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_5393874944_to_5771362304
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:42:07.208211+00:00
-- url     : https://prove2.me/submissions/d55382d6-10f6-4f76-be23-887083bc06d6

import Theorems.hex_64.hex_3d.Thm_syracuse_descent_coprime_to_six_5393874944_to_5406457856
import Theorems.hex_41.hex_19.Thm_syracuse_descent_coprime_to_six_5406457856_to_5419040768
import Theorems.hex_18.hex_84.Thm_syracuse_descent_coprime_to_six_5419040768_to_5431623680
import Theorems.hex_30.hex_e1.Thm_syracuse_descent_coprime_to_six_5431623680_to_5444206592
import Theorems.hex_0e.hex_95.Thm_syracuse_descent_coprime_to_six_5444206592_to_5456789504
import Theorems.hex_d9.hex_bc.Thm_syracuse_descent_coprime_to_six_5456789504_to_5469372416
import Theorems.hex_0c.hex_03.Thm_syracuse_descent_coprime_to_six_5469372416_to_5481955328
import Theorems.hex_3f.hex_62.Thm_syracuse_descent_coprime_to_six_5481955328_to_5494538240
import Theorems.hex_88.hex_06.Thm_syracuse_descent_coprime_to_six_5494538240_to_5507121152
import Theorems.hex_20.hex_79.Thm_syracuse_descent_coprime_to_six_5507121152_to_5519704064
import Theorems.hex_97.hex_50.Thm_syracuse_descent_coprime_to_six_5519704064_to_5532286976
import Theorems.hex_ec.hex_92.Thm_syracuse_descent_coprime_to_six_5532286976_to_5544869888
import Theorems.hex_be.hex_f0.Thm_syracuse_descent_coprime_to_six_5544869888_to_5557452800
import Theorems.hex_e6.hex_b8.Thm_syracuse_descent_coprime_to_six_5557452800_to_5570035712
import Theorems.hex_4c.hex_b5.Thm_syracuse_descent_coprime_to_six_5570035712_to_5582618624
import Theorems.hex_2a.hex_6c.Thm_syracuse_descent_coprime_to_six_5582618624_to_5595201536
import Theorems.hex_f3.hex_5e.Thm_syracuse_descent_coprime_to_six_5595201536_to_5607784448
import Theorems.hex_2f.hex_26.Thm_syracuse_descent_coprime_to_six_5607784448_to_5620367360
import Theorems.hex_4a.hex_18.Thm_syracuse_descent_coprime_to_six_5620367360_to_5632950272
import Theorems.hex_e5.hex_ef.Thm_syracuse_descent_coprime_to_six_5632950272_to_5645533184
import Theorems.hex_4c.hex_af.Thm_syracuse_descent_coprime_to_six_5645533184_to_5658116096
import Theorems.hex_c6.hex_bf.Thm_syracuse_descent_coprime_to_six_5658116096_to_5670699008
import Theorems.hex_a6.hex_a4.Thm_syracuse_descent_coprime_to_six_5670699008_to_5683281920
import Theorems.hex_c4.hex_92.Thm_syracuse_descent_coprime_to_six_5683281920_to_5695864832
import Theorems.hex_67.hex_54.Thm_syracuse_descent_coprime_to_six_5695864832_to_5708447744
import Theorems.hex_fe.hex_c0.Thm_syracuse_descent_coprime_to_six_5708447744_to_5721030656
import Theorems.hex_bf.hex_c1.Thm_syracuse_descent_coprime_to_six_5721030656_to_5733613568
import Theorems.hex_92.hex_39.Thm_syracuse_descent_coprime_to_six_5733613568_to_5746196480
import Theorems.hex_b9.hex_4c.Thm_syracuse_descent_coprime_to_six_5746196480_to_5758779392
import Theorems.hex_de.hex_8a.Thm_syracuse_descent_coprime_to_six_5758779392_to_5771362304

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [5393874944, 5771362304); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 5393874944 ≤ n) (hu : n < 5771362304) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 5582618624
  · by_cases hBand2 : n < 5481955328
    · by_cases hBand3 : n < 5431623680
      · by_cases hBand4 : n < 5406457856
        · exact syracuse_descent_coprime_to_six_5393874944_to_5406457856 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5419040768
          · exact syracuse_descent_coprime_to_six_5406457856_to_5419040768 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5419040768_to_5431623680 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5456789504
        · by_cases hBand5 : n < 5444206592
          · exact syracuse_descent_coprime_to_six_5431623680_to_5444206592 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5444206592_to_5456789504 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5469372416
          · exact syracuse_descent_coprime_to_six_5456789504_to_5469372416 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5469372416_to_5481955328 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 5532286976
      · by_cases hBand4 : n < 5507121152
        · by_cases hBand5 : n < 5494538240
          · exact syracuse_descent_coprime_to_six_5481955328_to_5494538240 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5494538240_to_5507121152 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5519704064
          · exact syracuse_descent_coprime_to_six_5507121152_to_5519704064 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5519704064_to_5532286976 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5557452800
        · by_cases hBand5 : n < 5544869888
          · exact syracuse_descent_coprime_to_six_5532286976_to_5544869888 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5544869888_to_5557452800 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5570035712
          · exact syracuse_descent_coprime_to_six_5557452800_to_5570035712 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5570035712_to_5582618624 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 5670699008
    · by_cases hBand3 : n < 5620367360
      · by_cases hBand4 : n < 5595201536
        · exact syracuse_descent_coprime_to_six_5582618624_to_5595201536 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5607784448
          · exact syracuse_descent_coprime_to_six_5595201536_to_5607784448 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5607784448_to_5620367360 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5645533184
        · by_cases hBand5 : n < 5632950272
          · exact syracuse_descent_coprime_to_six_5620367360_to_5632950272 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5632950272_to_5645533184 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5658116096
          · exact syracuse_descent_coprime_to_six_5645533184_to_5658116096 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5658116096_to_5670699008 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 5721030656
      · by_cases hBand4 : n < 5695864832
        · by_cases hBand5 : n < 5683281920
          · exact syracuse_descent_coprime_to_six_5670699008_to_5683281920 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5683281920_to_5695864832 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5708447744
          · exact syracuse_descent_coprime_to_six_5695864832_to_5708447744 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5708447744_to_5721030656 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 5746196480
        · by_cases hBand5 : n < 5733613568
          · exact syracuse_descent_coprime_to_six_5721030656_to_5733613568 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5733613568_to_5746196480 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 5758779392
          · exact syracuse_descent_coprime_to_six_5746196480_to_5758779392 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_5758779392_to_5771362304 n (by omega) (by omega) ho h3
