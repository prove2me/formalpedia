-- Prove2me | solution 2 for RleRelaxationV3.rayleigh_int_bound_and_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:02:47.09486+00:00
-- url     : https://prove2.me/submissions/f62e9b66-fa76-44a6-801c-ae2f90792844

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_0f.hex_8e.Thm_RleRelaxationV3_int_eq_of_sq_eq_zero
import Theorems.hex_d9.hex_8e.Thm_RleRelaxationV3_int_sq_nonneg
import Theorems.hex_54.hex_7e.Thm_RleRelaxationV3_rayleigh_int_identity

open RleRelaxationV3

theorem solution (x1 x2 x3 D num den : Int)
    (hsum : 34 * (x1 + x2 + x3) = 25 * D)
    (hnum : num = 25 * (x1 * x1 + x2 * x2 + x3 * x3) + 2 * (x1 * x2 + x2 * x3 + x3 * x1))
    (hden : den = 25 * (D * D)) :
    225 * den ≤ 1156 * num ∧
    (225 * den = 1156 * num → 102 * x1 = 25 * D ∧ 102 * x2 = 25 * D ∧ 102 * x3 = 25 * D) := by
  have hid :
      3 * (1156 * num - 225 * den) =
      27744 * ((x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1)) := by
    rw [hnum, hden]
    exact rayleigh_int_identity x1 x2 x3 D hsum
  have hs1 := int_sq_nonneg (x1 - x2)
  have hs2 := int_sq_nonneg (x2 - x3)
  have hs3 := int_sq_nonneg (x3 - x1)
  constructor
  · omega
  · intro heq
    have hz12 : (x1 - x2) * (x1 - x2) = 0 := by omega
    have hz23 : (x2 - x3) * (x2 - x3) = 0 := by omega
    have h12 := int_eq_of_sq_eq_zero x1 x2 hz12
    have h23 := int_eq_of_sq_eq_zero x2 x3 hz23
    exact ⟨by omega, by omega, by omega⟩
