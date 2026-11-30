-- Prove2me | solution 1 for GlobalTheory.KZ.ExpBound.series_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:49:48.786885+00:00
-- url     : https://prove2.me/submissions/6dd4f9c4-d83e-43f9-be0d-91dce7fe2c06

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_d5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionTendstoConstTermExponential
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ExpBound
namespace GlobalTheory.KZ.ExpBound
theorem _root_.solution (a : ℕ → ℂ) (ψ : ℂ → ℂ) (C : ℝ)
    (hs : ∀ z : ℂ, C < z.im →
      HasSum (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) (ψ z)) :
    ∃ B t : ℝ, ∀ w : ℂ, t < w.im → ‖ψ w - a 0‖ ≤ B * Real.exp (-(2 * Real.pi * (w.im - t))) := by
  have hnorm : ∀ (n : ℕ) (z : ℂ), ‖a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ =
      ‖a n‖ * Real.exp (-(2 * Real.pi * n * z.im)) := by
    intro n z
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  set t0 : ℝ := C + 1 with ht0
  have hz0 : ((t0 : ℂ) * Complex.I).im = t0 := by simp
  have hsm : Summable (fun n : ℕ => ‖a n‖ * Real.exp (-(2 * Real.pi * n * t0))) := by
    have h1 := (hs ((t0 : ℂ) * Complex.I) (by rw [hz0]; linarith)).summable
    have h2 := summable_norm_iff.mpr h1
    simpa only [hnorm, hz0] using h2
  set B0 : ℝ := ∑' n : ℕ, ‖a n‖ * Real.exp (-(2 * Real.pi * n * t0)) with hB0
  have hle : ∀ n : ℕ, ‖a n‖ * Real.exp (-(2 * Real.pi * n * t0)) ≤ B0 := fun n =>
    hsm.le_tsum n (fun j _ => by positivity)
  have hB0nn : 0 ≤ B0 := tsum_nonneg (fun j => by positivity)
  refine ⟨2 * B0, t0 + 1, fun w hw => ?_⟩
  set ρ : ℝ := Real.exp (-(2 * Real.pi * (w.im - t0))) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hpi := Real.pi_gt_three
  have hρ2 : ρ ≤ 1 / 2 := by
    have h1 : 1 ≤ 2 * Real.pi * (w.im - t0) := by nlinarith
    have h2 := Real.add_one_le_exp (2 * Real.pi * (w.im - t0))
    rw [hρ, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hsh := (hasSum_nat_add_iff' 1).mpr (hs w (by linarith))
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at hsh
  have hg : HasSum (fun n : ℕ => B0 * ρ * ρ ^ n) (B0 * ρ * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ0.le (by linarith)).mul_left _
  have hb := tsum_of_norm_bounded hg (f := fun n : ℕ =>
      a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * w)) (fun n => by
    rw [hnorm]
    have e : Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * w.im)) =
        Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t0)) * ρ ^ (n + 1) := by
      rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [e, ← mul_assoc, mul_assoc B0, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (hle (n + 1)) (by positivity))
  rw [hsh.tsum_eq] at hb
  have h3 : B0 * ρ * (1 - ρ)⁻¹ ≤ 2 * B0 * ρ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hB0nn hρ0.le) (show 0 ≤ 1 - 2 * ρ by linarith)]
  have h4 : ρ ≤ Real.exp (-(2 * Real.pi * (w.im - (t0 + 1)))) := by
    rw [hρ]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc ‖ψ w - a 0‖ ≤ B0 * ρ * (1 - ρ)⁻¹ := hb
    _ ≤ 2 * B0 * ρ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
end GlobalTheory.KZ.ExpBound
