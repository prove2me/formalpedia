-- Prove2me | Definitions.hex_a8.hex_28.Def_DSubmissionAdaptiveNativeLinearMiddleEnvelope2
-- name    : DSubmissionAdaptiveNativeLinearMiddleEnvelope2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:13:03.020648+00:00
-- url     : https://prove2.me/theorems/a828139f-d675-5bca-9693-c30cca75fe56
-- title:
--   D module Submission.AdaptiveNative.LinearMiddleEnvelope
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4b.hex_86.Def_DSubmissionAdaptiveNativeAdaptiveWalshRecurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Polynomial factors in the repair-free work envelope

The recurrence charges volume separately. These bounds absorb any
fixed polynomial in the bit length into the strict exponent margins.
-/

namespace AdaptiveDFT.LinearMiddleEnvelope

open AdaptiveWalshRecurrence Filter

theorem logWidth_nonneg' (k : ℕ) : 0 ≤ logWidth k := by
  unfold logWidth
  exact Real.log_nonneg (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])

theorem logWidth_atTop__me7a236 : Tendsto logWidth atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  apply tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
  exact tendsto_natCast_atTop_atTop

/-- A fixed polynomial in log width fits any positive margin in the
square-root exponential. -/
theorem absorb {a b : ℝ} (hab : a < b) (M : ℝ) (p : ℕ) :
    ∀ᶠ k in atTop, M * (1 + logWidth k)^p * squareRootEnvelope a k ≤
      squareRootEnvelope b k := by
  let δ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  let c : ℝ := max 1 M
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcM : M ≤ c := le_max_right _ _
  have hpow := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)
  let q := δ / (4 * ((p : ℝ) + 1))
  have hq : 0 < q := div_pos hδ (by positivity)
  have ht : Tendsto (fun k => 1 + logWidth k) atTop atTop := by
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) logWidth_atTop__me7a236
  filter_upwards [(hpow.comp_tendsto ht).def hq, logWidth_atTop__me7a236.eventually_ge_atTop 1,
    logWidth_atTop__me7a236.eventually_ge_atTop ((2 * Real.log c / δ)^2)] with k hk hlarge hconst
  let x := logWidth k
  let F := Real.sqrt x
  have hx : 0 ≤ x := logWidth_nonneg' k
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hl : 0 ≤ Real.log (1+x) := Real.log_nonneg (by linarith)
  have hks : Real.log (1 + x) ≤ q * Real.sqrt (1 + x) := by
    change ‖Real.log (1+x)‖ ≤ q * ‖(1+x)^(1/2 : ℝ)‖ at hk
    simpa only [Real.norm_of_nonneg hl, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hk
  have hs : Real.sqrt (1+x) ≤ 2 * F := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    dsimp [F]
    rw [mul_pow, Real.sq_sqrt hx]
    linarith
  have hlog : (p : ℝ) * Real.log (1+x) ≤ δ * F / 2 := by
    have hp := mul_le_mul_of_nonneg_left
      (hks.trans (mul_le_mul_of_nonneg_left hs hq.le)) (Nat.cast_nonneg p)
    have hqeq : q * (4 * ((p : ℝ) + 1)) = δ := div_mul_cancel₀ _ (by positivity)
    have hqy : (p : ℝ) * q * 2 ≤ δ / 2 := by linarith only [hqeq, hq]
    have hmul := mul_le_mul_of_nonneg_right hqy hF
    nlinarith only [hp, hmul]
  have hconst' : Real.log c ≤ δ * F / 2 := by
    have h := (div_le_iff₀ hδ).mp (Real.le_sqrt_of_sq_le hconst : 2*Real.log c/δ ≤ F)
    linarith
  calc
    _ ≤ c * (1+x)^p * squareRootEnvelope a k := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcM (pow_nonneg (by linarith) _)) (Real.exp_nonneg _)
    _ = Real.exp (Real.log c + (p : ℝ) * Real.log (1+x) + a*F) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hc, Real.exp_nat_mul,
        Real.exp_log (show 0 < 1+x by linarith)]
      rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by change _ ≤ b*F; nlinarith only [hlog, hconst'])

/-- The axis multiplier fits the recurrence threshold once its residual
factors are bounded by a fixed polynomial in log width. -/
theorem axis_exp_budget (M : ℝ) (p : ℕ) :
    ∀ᶠ k in atTop,
      let m := linearQueryCount k
      M * (1 + logWidth k)^p *
        Real.exp ((linearLabelWidth m : ℝ) * Real.log 3 +
          (linearAlphabetBits m : ℝ) * Real.log 2 / 2) ≤ squareRootEnvelope (39/32) k := by
  have hmargin := linearMiddle_margins.2.1
  filter_upwards [absorb hmargin (max 1 M * Real.exp 9) p] with k hk
  let x := logWidth k
  have hx : 0 ≤ x := logWidth_nonneg' k
  intro m
  have hb := Real.exp_le_exp.mpr (linearQuery_label_balance k)
  have hmain :
      Real.exp ((linearLabelWidth m : ℝ) * Real.log 3 +
          (linearAlphabetBits m : ℝ) * Real.log 2 / 2) ≤
        Real.exp 9 * squareRootEnvelope (2 * Real.sqrt (Real.log 3 / 3)) k := by
    unfold squareRootEnvelope
    rw [mul_comm (Real.exp 9), ← Real.exp_add]
    exact hb
  calc
    _ ≤ max 1 M * (1 + x)^p *
        Real.exp ((linearLabelWidth m : ℝ) * Real.log 3 +
          (linearAlphabetBits m : ℝ) * Real.log 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity)
    _ ≤ max 1 M * (1 + x)^p *
        (Real.exp 9 * squareRootEnvelope (2 * Real.sqrt (Real.log 3 / 3)) k) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring
    _ ≤ _ := hk

end AdaptiveDFT.LinearMiddleEnvelope


