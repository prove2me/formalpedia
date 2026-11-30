-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_20971520_to_423624704
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-26T05:31:14.826324+00:00
-- url     : https://prove2.me/submissions/58fbd71e-a419-4fb8-9d5b-cfe86f8f2dcf

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Theorems.hex_bd.hex_f4.Thm_syracuse_descent_coprime_to_six_20971520_to_33554432
import Theorems.hex_86.hex_5d.Thm_syracuse_descent_coprime_to_six_33554432_to_46137344
import Theorems.hex_08.hex_b6.Thm_syracuse_descent_coprime_to_six_46137344_to_58720256
import Theorems.hex_79.hex_5d.Thm_syracuse_descent_coprime_to_six_58720256_to_71303168
import Theorems.hex_3d.hex_1d.Thm_syracuse_descent_coprime_to_six_71303168_to_83886080
import Theorems.hex_77.hex_d5.Thm_syracuse_descent_coprime_to_six_83886080_to_96468992
import Theorems.hex_34.hex_88.Thm_syracuse_descent_coprime_to_six_96468992_to_109051904
import Theorems.hex_ac.hex_61.Thm_syracuse_descent_coprime_to_six_109051904_to_121634816
import Theorems.hex_a8.hex_d7.Thm_syracuse_descent_coprime_to_six_121634816_to_134217728
import Theorems.hex_3e.hex_8a.Thm_syracuse_descent_coprime_to_six_134217728_to_146800640
import Theorems.hex_a7.hex_69.Thm_syracuse_descent_coprime_to_six_146800640_to_159383552
import Theorems.hex_34.hex_57.Thm_syracuse_descent_coprime_to_six_159383552_to_171966464
import Theorems.hex_b1.hex_56.Thm_syracuse_descent_coprime_to_six_171966464_to_184549376
import Theorems.hex_2d.hex_f6.Thm_syracuse_descent_coprime_to_six_184549376_to_197132288
import Theorems.hex_88.hex_c7.Thm_syracuse_descent_coprime_to_six_197132288_to_209715200
import Theorems.hex_39.hex_a7.Thm_syracuse_descent_coprime_to_six_209715200_to_222298112
import Theorems.hex_e9.hex_63.Thm_syracuse_descent_coprime_to_six_222298112_to_234881024
import Theorems.hex_ef.hex_cd.Thm_syracuse_descent_coprime_to_six_234881024_to_247463936
import Theorems.hex_47.hex_1f.Thm_syracuse_descent_coprime_to_six_247463936_to_260046848
import Theorems.hex_81.hex_7f.Thm_syracuse_descent_coprime_to_six_260046848_to_272629760
import Theorems.hex_b0.hex_56.Thm_syracuse_descent_coprime_to_six_272629760_to_285212672
import Theorems.hex_c9.hex_8c.Thm_syracuse_descent_coprime_to_six_285212672_to_297795584
import Theorems.hex_a3.hex_77.Thm_syracuse_descent_coprime_to_six_297795584_to_310378496
import Theorems.hex_48.hex_27.Thm_syracuse_descent_coprime_to_six_310378496_to_322961408
import Theorems.hex_ae.hex_a0.Thm_syracuse_descent_coprime_to_six_322961408_to_335544320
import Theorems.hex_e8.hex_b4.Thm_syracuse_descent_coprime_to_six_335544320_to_348127232
import Theorems.hex_f4.hex_89.Thm_syracuse_descent_coprime_to_six_348127232_to_360710144
import Theorems.hex_c6.hex_51.Thm_syracuse_descent_coprime_to_six_360710144_to_373293056
import Theorems.hex_a5.hex_a0.Thm_syracuse_descent_coprime_to_six_373293056_to_385875968
import Theorems.hex_04.hex_61.Thm_syracuse_descent_coprime_to_six_385875968_to_398458880
import Theorems.hex_75.hex_6b.Thm_syracuse_descent_coprime_to_six_398458880_to_411041792
import Theorems.hex_e3.hex_54.Thm_syracuse_descent_coprime_to_six_411041792_to_423624704
set_option maxHeartbeats 0 in
theorem solution (n : ℕ) (hl : 20971520 ≤ n) (hu : n < 423624704) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 222298112
  · by_cases hBand2 : n < 121634816
    · by_cases hBand3 : n < 71303168
      · by_cases hBand4 : n < 46137344
        · by_cases hBand5 : n < 33554432
          · exact syracuse_descent_coprime_to_six_20971520_to_33554432 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_33554432_to_46137344 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 58720256
          · exact syracuse_descent_coprime_to_six_46137344_to_58720256 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_58720256_to_71303168 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 96468992
        · by_cases hBand5 : n < 83886080
          · exact syracuse_descent_coprime_to_six_71303168_to_83886080 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_83886080_to_96468992 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 109051904
          · exact syracuse_descent_coprime_to_six_96468992_to_109051904 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_109051904_to_121634816 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 171966464
      · by_cases hBand4 : n < 146800640
        · by_cases hBand5 : n < 134217728
          · exact syracuse_descent_coprime_to_six_121634816_to_134217728 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_134217728_to_146800640 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 159383552
          · exact syracuse_descent_coprime_to_six_146800640_to_159383552 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_159383552_to_171966464 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 197132288
        · by_cases hBand5 : n < 184549376
          · exact syracuse_descent_coprime_to_six_171966464_to_184549376 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_184549376_to_197132288 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 209715200
          · exact syracuse_descent_coprime_to_six_197132288_to_209715200 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_209715200_to_222298112 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 322961408
    · by_cases hBand3 : n < 272629760
      · by_cases hBand4 : n < 247463936
        · by_cases hBand5 : n < 234881024
          · exact syracuse_descent_coprime_to_six_222298112_to_234881024 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_234881024_to_247463936 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 260046848
          · exact syracuse_descent_coprime_to_six_247463936_to_260046848 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_260046848_to_272629760 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 297795584
        · by_cases hBand5 : n < 285212672
          · exact syracuse_descent_coprime_to_six_272629760_to_285212672 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_285212672_to_297795584 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 310378496
          · exact syracuse_descent_coprime_to_six_297795584_to_310378496 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_310378496_to_322961408 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 373293056
      · by_cases hBand4 : n < 348127232
        · by_cases hBand5 : n < 335544320
          · exact syracuse_descent_coprime_to_six_322961408_to_335544320 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_335544320_to_348127232 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 360710144
          · exact syracuse_descent_coprime_to_six_348127232_to_360710144 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_360710144_to_373293056 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 398458880
        · by_cases hBand5 : n < 385875968
          · exact syracuse_descent_coprime_to_six_373293056_to_385875968 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_385875968_to_398458880 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 411041792
          · exact syracuse_descent_coprime_to_six_398458880_to_411041792 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_411041792_to_423624704 n (by omega) (by omega) ho h3
