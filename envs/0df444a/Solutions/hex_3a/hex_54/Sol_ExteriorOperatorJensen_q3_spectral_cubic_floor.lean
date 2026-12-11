-- Prove2me | solution 1 for ExteriorOperatorJensen.q3_spectral_cubic_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:08:02.069069+00:00
-- url     : https://prove2.me/submissions/1efd09fa-b669-4aff-8d34-5d53b16a3195

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS
import Theorems.hex_ef.hex_0a.Thm_ExteriorOperatorJensen_cubic_floor_two_pos
import Theorems.hex_c0.hex_33.Thm_ExteriorOperatorJensen_sq_nonneg
import Theorems.hex_fa.hex_68.Thm_ExteriorOperatorJensen_sum_cubes_eq_three_prod

open ExteriorOperatorJensen

theorem solution (x y z M : Int)
    (hsum : x + y + z = 0) (hx : -M ≤ x) (hy : -M ≤ y) (hz : -M ≤ z) :
    0 ≤ M * (x * x + y * y + z * z) + 2 * (x * x * x + y * y * y + z * z * z) := by
  rw [sum_cubes_eq_three_prod x y z hsum]
  have hM0 : 0 ≤ M := by omega
  have hsq : 0 ≤ x * x + y * y + z * z := by
    have s1 := sq_nonneg x; have s2 := sq_nonneg y; have s3 := sq_nonneg z; omega
  have hMsq : 0 ≤ M * (x * x + y * y + z * z) := Int.mul_nonneg hM0 hsq
  -- Case split constructively on whether x*y*z >= 0 or < 0
  if hxyz : 0 ≤ x * (y * z) then
    omega
  else
    -- Since x + y + z = 0 and x*y*z < 0, exactly one of x, y, z is negative and two are positive!
    if hxn : x < 0 then
      if hyn : y < 0 then
        -- x < 0, y < 0 => z = -(x+y) > 0 => x*(y*z) > 0, impossible!
        have hp : 0 ≤ x * (y * z) := by
          have h1 : 0 ≤ (-x) * (-y) := Int.mul_nonneg (by omega) (by omega)
          have h2 : (-x) * (-y) = x * y := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          have h3 : 0 ≤ (x * y) * z := Int.mul_nonneg (by omega) (by omega)
          rw [← Int.mul_assoc]
          exact h3
        omega
      else
        if hzn : z < 0 then
          have hp : 0 ≤ x * (y * z) := by
            have h1 : 0 ≤ (-x) * (-z) := Int.mul_nonneg (by omega) (by omega)
            have h2 : (-x) * (-z) = x * z := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            have h3 : 0 ≤ y * (x * z) := Int.mul_nonneg (by omega) (by omega)
            have h4 : y * (x * z) = x * (y * z) := by
              rw [← Int.mul_assoc, Int.mul_comm y x, Int.mul_assoc]
            omega
          omega
        else
          -- x < 0, y >= 0, z >= 0, -x = y + z <= M
          have hcore := cubic_floor_two_pos y z M (by omega) (by omega) (by omega)
          have hx_eq : x = -(y + z) := by omega
          have hxx : x * x = (y + z) * (y + z) := by
            rw [hx_eq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
          have hprod : x * (y * z) = -((y + z) * (y * z)) := by
            rw [hx_eq, Int.neg_mul]
          rw [hxx, hprod]
          omega
    else
      if hyn : y < 0 then
        if hzn : z < 0 then
          have hp : 0 ≤ x * (y * z) := by
            have h1 : 0 ≤ (-y) * (-z) := Int.mul_nonneg (by omega) (by omega)
            have h2 : (-y) * (-z) = y * z := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            exact Int.mul_nonneg (by omega) (by omega)
          omega
        else
          -- y < 0, x >= 0, z >= 0, -y = x + z <= M
          have hcore := cubic_floor_two_pos x z M (by omega) (by omega) (by omega)
          have hy_eq : y = -(x + z) := by omega
          have hyy : y * y = (x + z) * (x + z) := by
            rw [hy_eq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
          have hprod : x * (y * z) = -((x + z) * (x * z)) := by
            rw [hy_eq, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm x (x + z), Int.mul_assoc]
          rw [hyy, hprod]
          have hadd : x * x + (x + z) * (x + z) + z * z = (x + z) * (x + z) + x * x + z * z := by omega
          rw [hadd]
          omega
      else
        -- x >= 0, y >= 0, z < 0, -z = x + y <= M
        have hcore := cubic_floor_two_pos x y M (by omega) (by omega) (by omega)
        have hz_eq : z = -(x + y) := by omega
        have hzz : z * z = (x + y) * (x + y) := by
          rw [hz_eq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        have hprod : x * (y * z) = -((x + y) * (x * y)) := by
          rw [hz_eq, Int.mul_neg, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (x * y) (x + y)]
        rw [hzz, hprod]
        have hadd : x * x + y * y + (x + y) * (x + y) = (x + y) * (x + y) + x * x + y * y := by omega
        rw [hadd]
        omega
