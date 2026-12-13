-- Prove2me | Definitions.hex_cd.hex_65.Def_VSubmissionRecordFixedScales
-- name    : VSubmissionRecordFixedScales
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:26:16.893593+00:00
-- url     : https://prove2.me/theorems/cd6519b2-2fdf-5304-bb86-8bcc12916dab
-- title:
--   Van der Waerden module Submission.Record.FixedScales
-- statement:
--   Module `Submission.Record.FixedScales` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_b6.hex_a9.Def_VSubmissionRecordFixedParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

variable [cfg : FixedCoeff]
open Filter Topology

/-- Scale used for the low-light run descriptors in the short-period
argument: both the return cutoff and the number of heavy labels are at most
`D * ceil(log k)^2`, with `D = ceil(k^(a))`. -/
noncomputable def fixedScale (k : ℕ) : ℕ :=
  ⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ * ⌈Real.log k⌉₊ ^ 2

/-- Once `log k ≥ 1`, the two logarithmic ceiling factors in the short-run
cutoff are at least one, so the cutoff dominates its dimension scale. -/
theorem fixedScale_ge_dimension (k : ℕ) (hlog : 1 ≤ Real.log k) :
    (k : ℝ) ^ (fcA : ℝ) ≤ fixedScale k := by
  have hkpow : 0 ≤ (k : ℝ) ^ (fcA : ℝ) := by positivity
  have hceilPow : (k : ℝ) ^ (fcA : ℝ) ≤
      (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hceilLog : (1 : ℝ) ≤ (⌈Real.log k⌉₊ : ℝ) :=
    le_trans hlog (Nat.le_ceil _)
  unfold fixedScale
  push_cast
  have hlogsq : (1 : ℝ) ≤ (⌈Real.log k⌉₊ : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((⌈Real.log k⌉₊ : ℝ) - 1)]
  calc
    (k : ℝ) ^ (fcA : ℝ) ≤
        (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) := hceilPow
    _ = (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) * 1 := by ring
    _ ≤ (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) *
        (⌈Real.log k⌉₊ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hlogsq (by positivity)

theorem eventually_fixedScale_lt_subsqrt :
    ∀ᶠ k : ℕ in atTop,
      (fixedScale k : ℝ) < (k : ℝ) ^ ((fcA + fcE / 2) : ℝ) := by
  have hlogPow := Scaling.eventually_rpow_log_le (a := 0) (b := (fcE/8)) (C := 1) (eps := 1)
    (by linarith [fcEpos,fcBe, show fcA = 1/2 - fcE from rfl]) (by norm_num) (by norm_num)
  have hlogat := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (1 : ℝ))
  have habsorb := Scaling.eventually_rpow_le
    (a := (fcA+fcE/4)) (b := (fcA + fcE / 2)) (C := 9) (eps := 1)
    (by linarith [fcEpos,fcBe, show fcA = 1/2 - fcE from rfl]) (by norm_num) (by norm_num)
  filter_upwards [hlogPow, hlogat, habsorb, eventually_ge_atTop (64 : ℕ)]
    with k hlogpow hlogat habsorb hk64
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hlog : 1 ≤ Real.log (k : ℝ) := by simpa using hlogat
  have hlogSmall : Real.log (k : ℝ) ≤ (k : ℝ) ^ ((fcE/8) : ℝ) := by
    simpa using hlogpow
  have hpowSmall : (k : ℝ) ^ (fcA : ℝ) *
      ((k : ℝ) ^ ((fcE/8) : ℝ)) ^ 2 = (k : ℝ) ^ ((fcA+fcE/4) : ℝ) := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((fcE/8) : ℝ)) 2,
      ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]
    push_cast; ring_nf
  have hceilPow : ((⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ (fcA : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) (fcA : ℝ))
    have hone : (1 : ℝ) ≤ (k : ℝ) ^ (fcA : ℝ) :=
      Real.one_le_rpow hk1 (by linarith [fcApos,fcEpos])
    exact_mod_cast (show (⌈(k : ℝ) ^ (fcA : ℝ)⌉₊ : ℝ) ≤
      2 * (k : ℝ) ^ (fcA : ℝ) by linarith)
  have hceilLog : ((⌈Real.log k⌉₊ : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ ((fcE/8) : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (le_of_lt (by linarith : 0 < Real.log (k : ℝ)))
    have hone : (1 : ℝ) ≤ (k : ℝ) ^ ((fcE/8) : ℝ) :=
      Real.one_le_rpow hk1 (by linarith [fcApos,fcEpos])
    have hadd : Real.log (k : ℝ) + 1 ≤
        2 * (k : ℝ) ^ ((fcE/8) : ℝ) := by
      calc
        _ ≤ (k : ℝ) ^ ((fcE/8) : ℝ) + 1 := by
          calc
            _ = 1 + Real.log (k : ℝ) := by ring
            _ ≤ 1 + (k : ℝ) ^ ((fcE/8) : ℝ) := by
              simpa [add_comm] using add_le_add_left hlogSmall 1
            _ = (k : ℝ) ^ ((fcE/8) : ℝ) + 1 := by ring
        _ ≤ 2 * (k : ℝ) ^ ((fcE/8) : ℝ) := by
          calc
            _ ≤ (k : ℝ) ^ ((fcE/8) : ℝ) + (k : ℝ) ^ ((fcE/8) : ℝ) := by
              simpa [two_mul] using add_le_add_left hone ((k : ℝ) ^ ((fcE/8) : ℝ))
            _ = 2 * (k : ℝ) ^ ((fcE/8) : ℝ) := by ring
    exact_mod_cast (lt_of_lt_of_le hceil hadd).le
  have hceilLogSq : ((⌈Real.log k⌉₊ : ℕ) : ℝ) ^ 2 ≤
      (2 * (k : ℝ) ^ ((fcE/8) : ℝ)) ^ 2 := by
    have hdiff : 0 ≤ 2 * (k : ℝ) ^ ((fcE/8) : ℝ) -
        (⌈Real.log k⌉₊ : ℕ) := by linarith [hceilLog]
    have hsum : 0 ≤ 2 * (k : ℝ) ^ ((fcE/8) : ℝ) + (⌈Real.log k⌉₊ : ℕ) := by positivity
    nlinarith [mul_nonneg hdiff hsum]
  have hscale : (fixedScale k : ℝ) ≤
      8 * (k : ℝ) ^ ((fcA+fcE/4) : ℝ) := by
    unfold fixedScale
    push_cast
    calc
      _ ≤ 2 * (k : ℝ) ^ (fcA : ℝ) *
          (2 * (k : ℝ) ^ ((fcE/8) : ℝ)) ^ 2 :=
        mul_le_mul hceilPow hceilLogSq (by positivity) (by positivity)
      _ = 8 * ((k : ℝ) ^ (fcA : ℝ) *
          ((k : ℝ) ^ ((fcE/8) : ℝ)) ^ 2) := by ring
      _ = 8 * (k : ℝ) ^ ((fcA+fcE/4) : ℝ) := by rw [hpowSmall]
  calc
    (fixedScale k : ℝ) ≤ 8 * (k : ℝ) ^ ((fcA+fcE/4) : ℝ) := hscale
    _ < 9 * (k : ℝ) ^ ((fcA+fcE/4) : ℝ) := by
      have hp : 0 < (k : ℝ) ^ ((fcA+fcE/4) : ℝ) := Real.rpow_pos_of_pos hkpos _
      nlinarith
    _ ≤ (k : ℝ) ^ ((fcA + fcE / 2) : ℝ) := by simpa using habsorb

/-- The squared run-code cutoff is eventually smaller than the progression
length; this is the scale condition for the exact closest-return bound. -/
theorem eventually_fixedScale_sq_lt_k :
    ∀ᶠ k : ℕ in atTop, fixedScale k ^ 2 < k := by
  filter_upwards [eventually_fixedScale_lt_subsqrt,
      eventually_ge_atTop (2 : ℕ)] with k hscale hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by positivity
  have hscaleR : (fixedScale k : ℝ) < (k : ℝ) ^ ((fcA + fcE / 2) : ℝ) := hscale
  have hpow : ((k : ℝ) ^ ((fcA + fcE / 2) : ℝ)) ^ 2 =
      (k : ℝ) ^ ((2 * (fcA + fcE / 2)) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
    push_cast; ring_nf
  have hsmall : (k : ℝ) ^ ((2 * (fcA + fcE / 2)) : ℝ) < k := by
    have hexp : ((2 * (fcA + fcE / 2)) : ℝ) < 1 := by (try simp only [fcA, fcLoss] at * <;> linarith [fcEpos, fcEsmall, fcCe, fcBe, fcGe])
    have hkgt1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hkgt1 hexp
  have hsq : (fixedScale k : ℝ) ^ 2 < k := by
    nlinarith [sq_nonneg ((fixedScale k : ℝ)), hpow, hsmall]
  exact_mod_cast hsq

/-- All elementary cutoff side conditions needed by the short-return
reduction hold simultaneously for sufficiently large lengths. -/
theorem eventually_fixedScale_return_bounds :
    ∀ᶠ k : ℕ in atTop,
      0 < fixedScale k ∧ 2 * fixedScale k ≤ k ∧
        fixedScale k ^ 2 ≤ k := by
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlog, eventually_fixedScale_sq_lt_k] with k hlog hsq
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hdim : (k : ℝ) ^ (fcA : ℝ) ≤ fixedScale k :=
    fixedScale_ge_dimension k hlog
  have hone : (1 : ℝ) ≤ (k : ℝ) ^ (fcA : ℝ) :=
    Real.one_le_rpow hk1 (by linarith [fcApos,fcEpos])
  have hposR : (0 : ℝ) < fixedScale k := lt_of_lt_of_le
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hone) hdim
  have hposN : 0 < fixedScale k := by exact_mod_cast hposR
  exact ⟨hposN, by nlinarith [Nat.one_le_of_lt hposN], hsq.le⟩

theorem fixed_eventually_oneNinth_runCode_entropy : ∀ᶠ k : ℕ in atTop,
    ∀ h M : ℕ, h ≤ 2 * k → M ≤ fixedScale k →
      (M : ℝ) * Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
        (k : ℝ) ^ (-fcB : ℝ) * k / 16 := by
  have hlogPower := Scaling.eventually_rpow_log_le (a := (fcA + fcE / 2)) (b := (1 - fcB))
    (C := 4) (eps := 1 / 16)
    (by linarith [fcEpos,fcBe, show fcA = 1/2 - fcE from rfl]) (by norm_num) (by norm_num)
  filter_upwards [hlogPower, eventually_fixedScale_lt_subsqrt, eventually_ge_atTop (64 : ℕ)]
    with k hpow hscale hk64 h M hh hM
  have hD := hscale.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega) : (1:ℝ) ≤ k)
  have hhNat : (2 * h * k * k + 1 : ℕ) ≤ k ^ 4 := by
    have hh' : (h : ℝ) ≤ 2 * k := by exact_mod_cast hh
    have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
    have hlarge : 4 * (k : ℝ) ^ 3 + 1 ≤ (k : ℝ) ^ 4 := by
      have hcube : (0 : ℝ) ≤ (k : ℝ) ^ 3 :=
        mul_nonneg (sq_nonneg (k : ℝ)) (by positivity)
      have hprod := mul_nonneg hcube (by linarith : (0 : ℝ) ≤ k - 5)
      have hkcube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by
        exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)
      have hprod' : 5 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
        nlinarith [hprod]
      linarith
    have hh2 := mul_le_mul_of_nonneg_right hh' (sq_nonneg (k : ℝ))
    exact_mod_cast (show 2 * (h : ℝ) * (k : ℝ) * (k : ℝ) + 1 ≤ (k : ℝ) ^ 4 by nlinarith [hh2, hlarge])
  have hlogbase : Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤ 4 * Real.log k := by
    have hcast : ((2 * h * k * k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hhNat
    calc
      _ ≤ Real.log ((k : ℝ) ^ 4) := Real.log_le_log (by positivity) hcast
      _ = 4 * Real.log k := by rw [Real.log_pow]; norm_num
  have hMcast : (M : ℝ) ≤ (k : ℝ) ^ ((fcA + fcE / 2) : ℝ) :=
    le_trans (by exact_mod_cast hM) hD
  have hprod : (M : ℝ) * Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
      4 * (k : ℝ) ^ ((fcA + fcE / 2) : ℝ) * Real.log k := by
    calc
      _ ≤ (M : ℝ) * (4 * Real.log k) := mul_le_mul_of_nonneg_left hlogbase (by positivity)
      _ ≤ ((k : ℝ) ^ ((fcA + fcE / 2) : ℝ)) * (4 * Real.log k) :=
        mul_le_mul_of_nonneg_right hMcast (by positivity)
      _ = _ := by ring
  have htarget := hpow
  have hpowtarget : (k : ℝ) ^ (-fcB : ℝ) * k / 16 =
      (1 / 16 : ℝ) * (k : ℝ) ^ ((1 - fcB) : ℝ) := by
    calc
      _ = ((k : ℝ) ^ (-fcB : ℝ) * (k : ℝ) ^ (1 : ℝ)) / 16 := by rw [Real.rpow_one]
      _ = ((k : ℝ) ^ ((-fcB : ℝ) + 1)) / 16 := by rw [← Real.rpow_add hkpos]
      _ = (1 / 16 : ℝ) * (k : ℝ) ^ ((1 - fcB) : ℝ) := by ring_nf
  rw [hpowtarget]
  exact hprod.trans hpow

/-- If a geometric key-word count has logarithm at most the natural
`k^(1-a) log k` scale, then it and the run descriptors together fit the
low-light union-bound entropy budget. This isolates the remaining geometric
counting obligation from its analytic absorption. -/
theorem fixed_eventually_oneNinth_total_runCode_entropy : ∀ᶠ k : ℕ in atTop,
    ∀ N h M : ℕ, h ≤ 2 * k → M ≤ fixedScale k →
      Real.log (N : ℝ) ≤ (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k →
      Real.log (N : ℝ) + (M : ℝ) *
        Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
          (k : ℝ) ^ (-fcB : ℝ) * k / 8 := by
  have hkey := Scaling.eventually_rpow_log_le
    (by (try simp only [fcA, fcLoss] at * <;> linarith [fcEpos, fcEsmall, fcCe, fcBe, fcGe]) : ((1 - fcA) : ℝ) < (1 - fcB))
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1 / 16)
  filter_upwards [fixed_eventually_oneNinth_runCode_entropy, hkey,
      eventually_ge_atTop (1 : ℕ)] with k hdesc hkey hk N h M hh hM hN
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have htarget : (k : ℝ) ^ (-fcB : ℝ) * k / 16 =
      (1 / 16 : ℝ) * (k : ℝ) ^ ((1 - fcB) : ℝ) := by
    calc
      _ = ((k : ℝ) ^ (-fcB : ℝ) * (k : ℝ) ^ (1 : ℝ)) / 16 := by rw [Real.rpow_one]
      _ = ((k : ℝ) ^ ((-fcB : ℝ) + 1)) / 16 := by rw [← Real.rpow_add hkpos]
      _ = (1 / 16 : ℝ) * (k : ℝ) ^ ((1 - fcB) : ℝ) := by ring_nf
  have hdesc' := hdesc h M hh hM
  have hkey' : (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k ≤
      (k : ℝ) ^ (-fcB : ℝ) * k / 16 := by
    rw [htarget]
    simpa only [one_mul] using hkey
  calc
    Real.log (N : ℝ) + (M : ℝ) *
        Real.log ((2 * h * k * k + 1 : ℕ) : ℝ)
      ≤ (k : ℝ) ^ (-fcB : ℝ) * k / 16 +
        (k : ℝ) ^ (-fcB : ℝ) * k / 16 :=
          add_le_add (hN.trans hkey') hdesc'
    _ = (k : ℝ) ^ (-fcB : ℝ) * k / 8 := by ring

theorem fixed_eventually_keyWord_count_log_bound_eight (C η : ℝ) (hC : 0 ≤ C)
    (hη : η < (1/8-fcC)) :
    ∀ᶠ k : ℕ in atTop,
      ∀ N D : ℕ,
        (D : ℝ) ≤ 2 * (k : ℝ) ^ (fcA : ℝ) →
        Real.log (N : ℝ) ≤ ((8 * fcC) + 8 * η) * (k : ℝ) ^
          ((1 - fcA) : ℝ) * Real.log k + C * D * Real.log k →
        Real.log (N : ℝ) ≤ (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k := by
  have hpow := Scaling.eventually_rpow_le
    (by (try simp only [fcA, fcLoss] at * <;> linarith [fcEpos, fcEsmall, fcCe, fcBe, fcGe]) : (fcA : ℝ) < (1 - fcA))
    (by positivity : (0:ℝ) ≤ 2 * C)
    (by linarith : (0:ℝ) < (1 - 8*fcC) - 8 * η)
  filter_upwards [hpow, eventually_ge_atTop (1 : ℕ)] with k hpow hk N D hD hN
  have hklog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hDterm : C * (D : ℝ) * Real.log k ≤
      ((1 - 8*fcC) - 8 * η : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k := by
    calc
      C * (D : ℝ) * Real.log k ≤
          C * (2 * (k : ℝ) ^ (fcA : ℝ)) * Real.log k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD (by exact_mod_cast hC)) hklog
      _ = (2 * C * (k : ℝ) ^ (fcA : ℝ)) * Real.log k := by ring
      _ ≤ ((1 - 8*fcC) - 8 * η : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k :=
        mul_le_mul_of_nonneg_right hpow hklog
  calc
    Real.log (N : ℝ) ≤
        ((8 * fcC) + 8 * η : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
          ((1 - 8*fcC) - 8 * η : ℝ) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k :=
      hN.trans (add_le_add (le_refl _) hDterm)
    _ = (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k := by ring

/-- Convert the actual quartic-band count `N ≤ k^(100D+20) q^8`
into the source-shaped logarithmic key-word budget. -/
theorem fixed_log_qpow_eight_count_bound {k q D N : ℕ} {η : ℝ}
    (hk : 3 ≤ k) (hD : 1 ≤ D) (hNpos : 0 < N)
    (hN : N ≤ k ^ (100 * D + 20) * q ^ 8)
    (hq : Real.log q ≤ (fcC + η) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k) :
    Real.log (N : ℝ) ≤ ((8 * fcC) + 8 * η) * (k : ℝ) ^
      ((1 - fcA) : ℝ) * Real.log k + 120 * D * Real.log k := by
  have hqNat : 0 < q := by
    by_contra hq0
    have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq0
    subst q
    simp at hN
    omega
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqNat
  have hklog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hNcast : (N : ℝ) ≤ (k : ℝ) ^ (100 * D + 20) * (q : ℝ) ^ 8 := by
    exact_mod_cast hN
  have hlog := Real.log_le_log (by exact_mod_cast hNpos) hNcast
  have hlogEq : Real.log ((k : ℝ) ^ (100 * D + 20) * (q : ℝ) ^ 8) =
      ((100 * D + 20 : ℕ) : ℝ) * Real.log k + 8 * Real.log q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlogEq] at hlog
  have hDterm : ((100 * D + 20 : ℕ) : ℝ) * Real.log k ≤
      120 * D * Real.log k := by
    have hDcast : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hcoeff : (100 * D + 20 : ℕ) ≤ 120 * D := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcoeff) hklog
  have hqterm := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 8)
  calc
    Real.log (N : ℝ) ≤ ((100 * D + 20 : ℕ) : ℝ) * Real.log k +
        8 * Real.log q := hlog
    _ ≤ 120 * D * Real.log k +
        8 * ((fcC + η) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k) :=
      add_le_add hDterm hqterm
    _ = ((8 * fcC) + 8 * η) * (k : ℝ) ^ ((1 - fcA) : ℝ) * Real.log k +
        120 * D * Real.log k := by ring

theorem fixed_eventually_oneNinth_source_runCode_entropy_eight (C η : ℝ)
    (hC : 0 ≤ C) (hη : η < (1/8-fcC)) :
    ∀ᶠ k : ℕ in atTop,
      ∀ N D h M : ℕ,
        (D : ℝ) ≤ 2 * (k : ℝ) ^ (fcA : ℝ) →
        h ≤ 2 * k → M ≤ fixedScale k →
        Real.log (N : ℝ) ≤ ((8 * fcC) + 8 * η) * (k : ℝ) ^
          ((1 - fcA) : ℝ) * Real.log k + C * D * Real.log k →
        Real.log (N : ℝ) + (M : ℝ) *
          Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤
            (k : ℝ) ^ (-fcB : ℝ) * k / 8 := by
  filter_upwards [fixed_eventually_keyWord_count_log_bound_eight C η hC hη,
      fixed_eventually_oneNinth_total_runCode_entropy] with k hNbound htotal N D h M hD hh hM hN
  exact htotal N h M hh hM (hNbound N D hD hN)

end OAI.QuantitativeVanDerWaerden


