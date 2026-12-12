-- Prove2me | solution 2 for MatroidHStarCore.affine_signed_preservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:35:17.126325+00:00
-- url     : https://prove2.me/submissions/450692bf-8257-466a-943f-81e10e9f3771

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (sgn a b : Int) (lam lamMax : Nat)
    (hle : lam ≤ lamMax)
    (h0 : 0 < sgn * a)
    (hmax : 0 < sgn * (a - (lamMax : Int) * b)) :
    0 < sgn * (a - (lam : Int) * b) := by
  by_cases hlm0 : lamMax = 0
  · have hl0 : lam = 0 := by omega
    subst hl0
    simpa using h0
  · by_cases hl0 : lam = 0
    · subst hl0
      simpa using h0
    · have hdiff : sgn * (a - (lam : Int) * b) * (lamMax : Int) =
          ((lamMax : Int) - (lam : Int)) * (sgn * a) +
          (lam : Int) * (sgn * (a - (lamMax : Int) * b)) := by
        rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_sub]
        have h1 : (lamMax : Int) * (sgn * a) = sgn * a * (lamMax : Int) := Int.mul_comm _ _
        have h3 : sgn * ((lam : Int) * b) * (lamMax : Int) =
            (lam : Int) * (sgn * ((lamMax : Int) * b)) := by ac_rfl
        rw [h1, h3]
        omega
      have hrem_nn : (0 : Int) ≤ (lamMax : Int) - (lam : Int) := by omega
      have hlam_pos : (0 : Int) < (lam : Int) := by omega
      have t1 : 0 ≤ ((lamMax : Int) - (lam : Int)) * (sgn * a) :=
        Int.mul_nonneg hrem_nn (by omega)
      have t2 : 0 < (lam : Int) * (sgn * (a - (lamMax : Int) * b)) :=
        Int.mul_pos hlam_pos hmax
      have hpos : 0 < sgn * (a - (lam : Int) * b) * (lamMax : Int) := by
        rw [hdiff]; omega
      by_cases hres : 0 < sgn * (a - (lam : Int) * b)
      · exact hres
      · exfalso
        have hle0 : sgn * (a - (lam : Int) * b) ≤ 0 := by omega
        have hmul_le0 : sgn * (a - (lam : Int) * b) * (lamMax : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hle0 (by omega)
        omega
