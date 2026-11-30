-- Prove2me | solution 1 for LiCriterion.XiGrowth.rpow_mul_exp_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:01:19.743747+00:00
-- url     : https://prove2.me/submissions/683bca3d-bbc1-4ea5-82f5-cca8e93162a6

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {u A p : ℝ} (hu : 0 < u) (hA : 0 ≤ A) (hp : 0 < p) :
    u ^ A * rexp (-(p * u)) ≤ rexp (A * Real.log (A / p)) := by
  rcases eq_or_lt_of_le hA with rfl | hA'
  · have : rexp (-(p * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith : -(p * u) ≤ 0)
    simpa using this
  -- `A > 0`: take logarithms.
  have hAp : 0 < A / p := div_pos hA' hp
  have hkey : A * Real.log u - p * u ≤ A * Real.log (A / p) := by
    -- `log (u * p / A) ≤ u * p / A - 1`
    have h := Real.log_le_sub_one_of_pos (x := u * p / A) (by positivity)
    have hlog : Real.log (u * p / A) = Real.log u - Real.log (A / p) := by
      rw [Real.log_div (by positivity) (ne_of_gt hA'), Real.log_div (ne_of_gt hA') (ne_of_gt hp),
        Real.log_mul (ne_of_gt hu) (ne_of_gt hp)]
      ring
    rw [hlog] at h
    have hmul := mul_le_mul_of_nonneg_left h hA
    have : A * (u * p / A - 1) = p * u - A := by field_simp
    nlinarith [hA'.le]
  calc u ^ A * rexp (-(p * u))
      = rexp (A * Real.log u) * rexp (-(p * u)) := by
        rw [Real.rpow_def_of_pos hu]; ring_nf
    _ = rexp (A * Real.log u - p * u) := by rw [← Real.exp_add]; ring_nf
    _ ≤ rexp (A * Real.log (A / p)) := Real.exp_le_exp.2 hkey
end LiCriterion.XiGrowth
