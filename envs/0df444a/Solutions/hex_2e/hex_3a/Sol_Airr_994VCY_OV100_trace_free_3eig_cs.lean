-- Prove2me | solution 1 for Airr_994VCY.OV100.trace_free_3eig_cs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:29:00.239604+00:00
-- url     : https://prove2.me/submissions/1bf5acd0-de3b-4f35-a69e-9da62f1eeaf4

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_4e.hex_fe.Thm_Airr_994VCY_OV100_sq_nonneg

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (x y z : Int) (hsum : x + y + z = 0) :
    2 * (x * x + y * y + z * z) - 3 * (x * x) = (y - z) * (y - z) ∧
    3 * (x * x) ≤ 2 * (x * x + y * y + z * z) := by
  have hz : z = -x - y := by omega
  have hsq : 0 ≤ (y - z) * (y - z) := sq_nonneg (y - z)
  have hexp : 2 * (x * x + y * y + z * z) - 3 * (x * x) = (y - z) * (y - z) := by
    subst hz
    have c1 : y * x = x * y := Int.mul_comm y x
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, c1]
    omega
  exact ⟨hexp, by omega⟩
