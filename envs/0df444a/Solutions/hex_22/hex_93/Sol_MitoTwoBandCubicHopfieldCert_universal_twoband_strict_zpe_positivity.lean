-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.universal_twoband_strict_zpe_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:24:56.196695+00:00
-- url     : https://prove2.me/submissions/c1a2d1a7-8232-4c3f-882d-80157f62be13

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution
    (s1 s2 s1_0 s2_0 s3 e1 e1_0 e2 e2_0 : Int)
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs1_0 : 0 < s1_0) (hs2_0 : 0 < s2_0) (hs3 : 0 < s3)
    (he1 : s1 * s1 - 2 * s2 = e1) (he1_0 : s1_0 * s1_0 - 2 * s2_0 = e1_0)
    (he2 : s2 * s2 - 2 * s1 * s3 = e2) (he2_0 : s2_0 * s2_0 - 2 * s1_0 * s3 = e2_0)
    (hlt1 : e1_0 < e1) (hlt2 : e2_0 < e2)
    (hamgm : 9 * s3 <= s1 * s2) (hamgm0 : 9 * s3 <= s1_0 * s2_0) :
    s1_0 < s1 := by
  by_cases hgt : s1_0 < s1
  · exact hgt
  · by_cases heq : s1 = s1_0
    · subst heq
      have hs2lt : s2 < s2_0 := by omega
      have hsq : s2 * s2 < s2_0 * s2_0 := by
        have h1 : s2 * s2 < s2 * s2_0 := Int.mul_lt_mul_of_pos_left hs2lt hs2
        have h2 : s2 * s2_0 < s2_0 * s2_0 := Int.mul_lt_mul_of_pos_right hs2lt hs2_0
        omega
      omega
    · have hlt : s1 < s1_0 := by omega
      have hd1 : 0 < s1_0 - s1 := by omega
      have hdiff_s1sq : s1_0 * s1_0 - s1 * s1 = (s1_0 - s1) * (s1_0 + s1) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm s1 s1_0]
        omega
      have h2ds2 : (s1_0 - s1) * (s1_0 + s1) < 2 * (s2_0 - s2) := by omega
      have hdiff_s2sq : s2_0 * s2_0 - s2 * s2 = (s2_0 - s2) * (s2_0 + s2) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm s2 s2_0]
        omega
      have h2s3 : (s2_0 - s2) * (s2_0 + s2) < 2 * (s1_0 - s1) * s3 := by
        have hre : 2 * (s1_0 - s1) * s3 = 2 * s1_0 * s3 - 2 * s1 * s3 := by
          rw [Int.mul_sub, Int.sub_mul]
        omega
      have hs2sum_pos : 0 < s2_0 + s2 := by omega
      have hstep :
          (s1_0 - s1) * (s1_0 + s1) * (s2_0 + s2) < 2 * (s2_0 - s2) * (s2_0 + s2) :=
        Int.mul_lt_mul_of_pos_right h2ds2 hs2sum_pos
      have hstep2 :
          2 * (s2_0 - s2) * (s2_0 + s2) < 4 * (s1_0 - s1) * s3 := by
        have hr : 2 * (s2_0 - s2) * (s2_0 + s2) = 2 * ((s2_0 - s2) * (s2_0 + s2)) := by
          rw [Int.mul_assoc]
        have hr2 : 4 * (s1_0 - s1) * s3 = 2 * (2 * (s1_0 - s1) * s3) := by
          have h4 : (4 : Int) = 2 * 2 := rfl
          rw [h4]
          ac_rfl
        omega
      have hchain : (s1_0 - s1) * ((s1_0 + s1) * (s2_0 + s2)) < (s1_0 - s1) * (4 * s3) := by
        have hL : (s1_0 - s1) * (s1_0 + s1) * (s2_0 + s2) =
                  (s1_0 - s1) * ((s1_0 + s1) * (s2_0 + s2)) := by rw [Int.mul_assoc]
        have hR : 4 * (s1_0 - s1) * s3 = (s1_0 - s1) * (4 * s3) := by ac_rfl
        omega
      have hbig : 18 * s3 < (s1_0 + s1) * (s2_0 + s2) := by
        have hexp :
            (s1_0 + s1) * (s2_0 + s2) =
            s1_0 * s2_0 + s1 * s2 + s1_0 * s2 + s1 * s2_0 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          omega
        have hp1 : 0 < s1_0 * s2 := Int.mul_pos hs1_0 hs2
        have hp2 : 0 < s1 * s2_0 := Int.mul_pos hs1 hs2_0
        omega
      have hcontra : (s1_0 - s1) * (4 * s3) < (s1_0 - s1) * ((s1_0 + s1) * (s2_0 + s2)) :=
        Int.mul_lt_mul_of_pos_left (by omega) hd1
      omega
