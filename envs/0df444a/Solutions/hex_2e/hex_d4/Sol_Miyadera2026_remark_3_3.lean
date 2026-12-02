-- Prove2me | solution 1 for Miyadera2026.remark_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:01:29.98905+00:00
-- url     : https://prove2.me/submissions/a20dd1a1-63c0-48ff-bc80-495b90d98cc4

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

open Finset Matrix Miyadera2026

theorem solution :
    HasSum (fun t : ℕ => phi⁻¹ ^ (t + 1) *
        (if (t + 1) % 3 = 0 then phi ^ 2 + 1 else if (t + 1) % 3 = 1 then -phi ^ 2 else -1))
      (-3 / 2) ∧
    (phi ^ 2 + 1) + 2 * (-3 / 2 : ℝ) = phi⁻¹ := by
  let r := phi⁻¹
  have hphi_sq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
  have hphi_gt : 1 < phi := Real.one_lt_goldenRatio
  have hphi_pos : 0 < phi := zero_lt_one.trans hphi_gt
  have hr_eq : r = phi - 1 := by
    change Real.goldenRatio⁻¹ = Real.goldenRatio - 1
    rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have hr_quad : r ^ 2 + r = 1 := by
    rw [hr_eq]
    nlinarith [hphi_sq]
  have hr_nonneg : 0 ≤ r := (inv_pos.mpr hphi_pos).le
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ hphi_gt
  have hratio : r ^ 3 < 1 := pow_lt_one₀ hr_nonneg hr_lt (by decide)
  refine ⟨?_, ?_⟩
  · let coeff (i : Fin 3) : ℝ := r ^ (i.val + 1) *
      (if (i.val + 1) % 3 = 0 then phi ^ 2 + 1 else if (i.val + 1) % 3 = 1 then -phi ^ 2 else -1)
    have hcoeff : ∑ i : Fin 3, coeff i = (-3 / 2 : ℝ) * (1 - r ^ 3) := by
      rw [Fin.sum_univ_three]
      change r ^ 1 * (-phi ^ 2) + r ^ 2 * (-1) + r ^ 3 * (phi ^ 2 + 1) = _
      rw [pow_one, show phi ^ 2 = r + 2 by linarith [hphi_sq, hr_eq]]
      linear_combination (r ^ 2 + r / 2 - 3 / 2) * hr_quad
    have hgeom := hasSum_geometric_of_lt_one (pow_nonneg hr_nonneg 3) hratio
    have hnorm : Summable (fun n : ℕ => ‖(r ^ 3) ^ n‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr_nonneg 3), abs_pow]
        using hgeom.summable
    have hprod := hgeom.mul (hasSum_fintype coeff)
      (summable_mul_of_summable_norm hnorm (hasSum_fintype (fun i => ‖coeff i‖)).summable)
    rw [hcoeff, mul_comm (-3 / 2 : ℝ), ← mul_assoc,
      inv_mul_cancel₀ (sub_pos.mpr hratio).ne', one_mul] at hprod
    apply (Nat.divModEquiv 3).symm.hasSum_iff.mp
    refine hprod.congr_fun ?_
    rintro ⟨n, i⟩
    have hindex : n * 3 + i.val + 1 = 3 * n + (i.val + 1) := by omega
    have hmod : (3 * n + (i.val + 1)) % 3 = (i.val + 1) % 3 := by omega
    change r ^ (n * 3 + i.val + 1) *
      (if (n * 3 + i.val + 1) % 3 = 0 then phi ^ 2 + 1
        else if (n * 3 + i.val + 1) % 3 = 1 then -phi ^ 2 else -1) = _
    rw [hindex, hmod, pow_add, pow_mul, mul_assoc]
  · change (phi ^ 2 + 1) + 2 * (-3 / 2 : ℝ) = r
    linarith [hphi_sq, hr_eq]

