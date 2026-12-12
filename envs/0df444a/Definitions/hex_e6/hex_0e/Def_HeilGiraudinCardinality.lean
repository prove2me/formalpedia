-- Prove2me | Definitions.hex_e6.hex_0e.Def_HeilGiraudinCardinality
-- name    : HeilGiraudinCardinality
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:31:05.750217+00:00
-- url     : https://prove2.me/theorems/e60eebc2-149a-55e4-92e8-9d1d5ca4bc6f
-- title:
--   Heilbronn Giraudin module GiraudinCardinality
-- statement:
--   Module `GiraudinCardinality` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinCardinality.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_e9.hex_6b.Def_HeilGiraudinScales
import Definitions.hex_7a.hex_3d.Def_HeilInterpolation

namespace Heilbronn.Giraudin

open Heilbronn.Interpolation

variable {γ : ℝ}

noncomputable section
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

/-- The main modulus exponent cancels the cutoff exponent to the exact
polynomial order used by the Giraudin sample-size calculation. -/
theorem main_modulus_volume_exponent_identity (r b : ℕ) :
    let B : ℝ := (r : ℝ) * b
    let h : ℝ := giraudinMainModulus r b
    h^84 / B^2516 = (r : ℝ)^84 * B^103240 := by
  dsimp
  have hmod : (giraudinMainModulus r b : ℝ) =
      (r : ℝ) * ((r : ℝ) * b)^1259 := by simp [giraudinMainModulus]
  rw [hmod, mul_pow, ← pow_mul]
  rw [show 1259 * 84 = 2516 + 103240 by norm_num, pow_add]
  field_simp

/-- Bertrand's first-prime interval gives the exact sixth-power scale for
`r*b`; this is the parameter form consumed by the volume identity. -/
theorem giraudin_r_times_b_sixth_power_bounds {r b : ℕ}
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    (giraudinPrimeConstant : ℝ) * (r : ℝ)^6 ≤ (r : ℝ) * b ∧
      (r : ℝ) * b ≤ (2 * (giraudinPrimeConstant : ℝ)) * (r : ℝ)^6 := by
  have hlo' : giraudinPrimeConstant * r^5 < b := by
    rw [giraudinPrimeSearchBound_eq] at hlo
    exact hlo
  have hhi' : b ≤ 2 * giraudinPrimeConstant * r^5 := by
    rw [giraudinPrimeSearchBound_eq] at hhi
    nlinarith
  have hloR : (giraudinPrimeConstant : ℝ) * (r : ℝ)^5 ≤ b := by exact_mod_cast hlo'.le
  have hhiR : (b : ℝ) ≤ 2 * (giraudinPrimeConstant : ℝ) * (r : ℝ)^5 := by exact_mod_cast hhi'
  constructor
  · calc
      (giraudinPrimeConstant : ℝ) * (r : ℝ)^6 =
          ((giraudinPrimeConstant : ℝ) * (r : ℝ)^5) * (r : ℝ) := by rw [pow_succ]; ring
      _ ≤ (b : ℝ) * r := mul_le_mul_of_nonneg_right hloR (by positivity)
      _ = (r : ℝ) * b := by ring
  · calc
      (r : ℝ) * b ≤ r * (2 * (giraudinPrimeConstant : ℝ) * (r : ℝ)^5) := by gcongr
      _ = 2 * (giraudinPrimeConstant : ℝ) * (r : ℝ)^6 := by ring

/-- The auxiliary-prime intervals and integer cutoff rounding give uniform
bounds for the volume divided by the cutoff, before converting powers of `r*b`
into powers of `r`. -/
theorem volume_cutoff_ratio_bounds {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    (r : ℝ)^84 * ((r : ℝ) * b)^103240 / (r : ℝ)^9 ≤
        (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ∧
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
        (3 * 2^12) * ((r : ℝ)^84 * ((r : ℝ) * b)^103240 / (r : ℝ)^9) := by
  let B : ℝ := (r : ℝ) * b
  let h : ℝ := giraudinMainModulus r b
  let N : ℝ := liftBoxSize r b q
  have hmod : h = (r : ℝ) * B^1259 := by simp [h, B]
  have hcut := cutoff_bounds hr hb
  have hτpos : 0 < (cutoff r b : ℝ) := lt_of_lt_of_le (by positivity) hcut.1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hqloR : h^6 ≤ (q : ℝ) := by
    have hh : (giraudinMainModulus r b : ℝ)^6 ≤ q := by exact_mod_cast hqlo
    simpa [h] using hh
  have hqhiR : (q : ℝ) ≤ 2 * h^6 := by
    have hh : (q : ℝ) ≤ 2 * (giraudinMainModulus r b : ℝ)^6 := by exact_mod_cast hqhi
    simpa [h] using hh
  have hqpowlo : h^84 ≤ (h * q)^12 := by
    have hq : h^7 ≤ h * q := by nlinarith [mul_le_mul_of_nonneg_left hqloR (by positivity : 0 ≤ h)]
    calc
      h^84 = (h^7)^12 := by rw [← pow_mul]
      _ ≤ (h * q)^12 := pow_le_pow_left₀ (by positivity) hq 12
  have hqpowhi : (h * q)^12 ≤ 2^12 * h^84 := by
    have hq : h * q ≤ 2 * h^7 := by nlinarith [mul_le_mul_of_nonneg_left hqhiR (by positivity : 0 ≤ h)]
    calc
      (h * q)^12 ≤ (2 * h^7)^12 := pow_le_pow_left₀ (by positivity) hq 12
      _ = 2^12 * h^84 := by rw [mul_pow, ← pow_mul]
  have hcube : N^3 * B^1257 * (r : ℝ)^9 = (h * q)^12 := by
    have hh := scale_identity_cube r b q
    simpa [N, B, h] using hh
  have hratio : N^3 / (cutoff r b : ℝ) =
      (h * q)^12 / (B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ)) := by
    rw [div_eq_div_iff (by positivity : (cutoff r b : ℝ) ≠ 0)
      (by positivity : B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ) ≠ 0)]
    nlinarith [hcube]
  have hdenlo : B^2516 / 3 ≤ B^1257 * (cutoff r b : ℝ) := by
    have hc := mul_le_mul_of_nonneg_left hcut.1 (by positivity : 0 ≤ B^1257)
    dsimp [B] at hc ⊢
    nlinarith [hc]
  have hdenhi : B^1257 * (cutoff r b : ℝ) ≤ B^2516 := by
    have hc := mul_le_mul_of_nonneg_left hcut.2 (by positivity : 0 ≤ B^1257)
    dsimp [B] at hc ⊢
    nlinarith [hc, hBpos]
  have hdenpos : 0 < B^1257 * (cutoff r b : ℝ) := by positivity
  have hdenhi' : B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ) ≤ B^2516 * (r : ℝ)^9 := by
    have hmul := mul_le_mul_of_nonneg_right hdenhi (show (0:ℝ) ≤ (r : ℝ)^9 by positivity)
    nlinarith [hmul]
  have hbase : h^84 / B^2516 = (r : ℝ)^84 * B^103240 := by
    rw [hmod, mul_pow, ← pow_mul]
    rw [show 1259 * 84 = 2516 + 103240 by norm_num, pow_add]
    field_simp
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr9 : (1 : ℝ) ≤ (r : ℝ)^9 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  have hdenlo' : B^2516 * (r : ℝ)^9 / 3 ≤ B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ) := by
    have hc := mul_le_mul_of_nonneg_left hcut.1
      (show (0:ℝ) ≤ B^1257 * (r : ℝ)^9 by positivity)
    dsimp [B] at hc ⊢
    nlinarith [hc]
  have hlow : (r : ℝ)^84 * B^103240 / (r : ℝ)^9 ≤
      (h * q)^12 / (B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ)) := by
    have hbase' : (r : ℝ)^84 * B^103240 / (r : ℝ)^9 = h^84 / (B^2516 * (r : ℝ)^9) := by
      rw [← hbase]; field_simp
    rw [hbase']
    calc
      h^84 / (B^2516 * (r : ℝ)^9) ≤ h^84 / (B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenhi'
      _ ≤ (h * q)^12 / (B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ)) :=
        div_le_div_of_nonneg_right hqpowlo (by positivity)
  have hupp : (h * q)^12 / (B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ)) ≤
      3 * 2^12 * ((r : ℝ)^84 * B^103240 / (r : ℝ)^9) := by
    have hbase' : (r : ℝ)^84 * B^103240 / (r : ℝ)^9 = h^84 / (B^2516 * (r : ℝ)^9) := by
      rw [← hbase]; field_simp
    rw [hbase']
    calc
      (h * q)^12 / (B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ)) ≤
          (2^12 * h^84) / (B^1257 * (r : ℝ)^9 * (cutoff r b : ℝ)) :=
        div_le_div_of_nonneg_right hqpowhi (by positivity)
      _ ≤ (2^12 * h^84) / (B^2516 * (r : ℝ)^9 / 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenlo'
      _ = 3 * 2^12 * (h^84 / (B^2516 * (r : ℝ)^9)) := by
        field_simp
  have hfinal :
      (r : ℝ)^84 * B^103240 / (r : ℝ)^9 ≤ N^3 / (cutoff r b : ℝ) ∧
        N^3 / (cutoff r b : ℝ) ≤ 3 * 2^12 * ((r : ℝ)^84 * B^103240 / (r : ℝ)^9) := by
    rw [hratio]
    exact ⟨hlow, hupp⟩
  simpa [N, B] using hfinal

/-- The full two-sided volume/cutoff estimate, with all three prime
parameters eliminated in favor of the source prime `r`. -/
theorem giraudin_volume_cutoff_prime_power_bounds {r b q : ℕ}
    (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    (giraudinPrimeConstant : ℝ)^103240 * (r : ℝ)^619515 ≤
        (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ∧
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
        (3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^103240) *
          (r : ℝ)^619515 := by
  have hratio := volume_cutoff_ratio_bounds hr hb hqlo hqhi
  have hB := giraudin_r_times_b_sixth_power_bounds hbl hbu
  have hrpow : 0 < (r : ℝ)^84 := by positivity
  have hpowlo := pow_le_pow_left₀ (by positivity) hB.1 103240
  have hpowhi := pow_le_pow_left₀ (by positivity) hB.2 103240
  constructor
  · calc
      (giraudinPrimeConstant : ℝ)^103240 * (r : ℝ)^619515 =
          ((r : ℝ)^84 / (r : ℝ)^9) * ((giraudinPrimeConstant : ℝ) * (r : ℝ)^6)^103240 := by
        rw [show (619515 : ℕ) = 84 - 9 + 6 * 103240 by norm_num]
        field_simp
      _ ≤ ((r : ℝ)^84 / (r : ℝ)^9) * ((r : ℝ) * b)^103240 :=
        mul_le_mul_of_nonneg_left hpowlo (by positivity)
      _ = (r : ℝ)^84 * ((r : ℝ) * b)^103240 / (r : ℝ)^9 := by ring
      _ ≤ (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := hratio.1
  · calc
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
          (3 * 2^12) * ((r : ℝ)^84 * ((r : ℝ) * b)^103240 / (r : ℝ)^9) := hratio.2
      _ ≤ (3 * 2^12) * ((r : ℝ)^84 *
          ((2 * (giraudinPrimeConstant : ℝ)) * (r : ℝ)^6)^103240 / (r : ℝ)^9) := by
        gcongr
      _ = (3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^103240) *
          (r : ℝ)^619515 := by
        rw [show (619515 : ℕ) = 84 - 9 + 6 * 103240 by norm_num, pow_add, pow_mul]
        field_simp
        ring

/-- The exact volume bounds imply constant-factor bounds for the real
sampling scale at the interpolation exponent. -/
theorem realSampleSize_fixed_factor_bounds {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    (giraudinPrimeConstant : ℝ)^51620 * (r : ℝ)^(giraudinAlpha γ) ≤
        realSampleSize γ r b q ∧
      realSampleSize γ r b q ≤
        Real.sqrt (3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^103240) *
          (r : ℝ)^(giraudinAlpha γ) := by
  have hX := giraudin_volume_cutoff_prime_power_bounds (by omega) hb hbl hbu hqlo hqhi
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have halpha : (r : ℝ)^(giraudinAlpha γ) =
      (r : ℝ)^γ * (r : ℝ)^(619515/2 : ℝ) := by
    rw [giraudinAlpha_eq, Real.rpow_add hrpos]
  have hpow : (r : ℝ)^(619515 : ℝ) = ((r : ℝ)^(619515/2 : ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
  have hpow' : (r : ℝ)^619515 = (r : ℝ)^(619515 : ℝ) := by norm_num
  have hCpow : (giraudinPrimeConstant : ℝ)^103240 =
      ((giraudinPrimeConstant : ℝ)^51620)^2 := by
    rw [show 103240 = 51620 * 2 by norm_num, ← pow_mul]
  have hlowroot : (giraudinPrimeConstant : ℝ)^51620 * (r : ℝ)^(619515/2 : ℝ) ≤
      Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ← hCpow, ← hpow]
    rw [← hpow']
    exact hX.1
  let K : ℝ := 3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^103240
  have hCpos : 0 < (giraudinPrimeConstant : ℝ) := by norm_num [giraudinPrimeConstant]
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by norm_num) hCpos.le) _)
  have hupproot : Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) ≤
      Real.sqrt K * (r : ℝ)^(619515/2 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ)) _)
    · rw [mul_pow, Real.sq_sqrt hK]
      rw [← hpow, ← hpow']
      simpa [K] using hX.2
  unfold realSampleSize
  constructor
  · rw [halpha]
    calc
      (giraudinPrimeConstant : ℝ)^51620 *
          ((r : ℝ)^γ * (r : ℝ)^(619515/2 : ℝ)) =
          (r : ℝ)^γ *
            ((giraudinPrimeConstant : ℝ)^51620 * (r : ℝ)^(619515/2 : ℝ)) := by ring
      _ ≤ (r : ℝ)^γ *
          Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) :=
        mul_le_mul_of_nonneg_left hlowroot
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ r) γ)
  · calc
      (r : ℝ)^γ *
          Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) ≤
          (r : ℝ)^γ * (Real.sqrt K * (r : ℝ)^(619515/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hupproot
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ r) γ)
      _ = Real.sqrt K *
          ((r : ℝ)^γ * (r : ℝ)^(619515/2 : ℝ)) := by ring
      _ = Real.sqrt K * (r : ℝ)^(giraudinAlpha γ) := by rw [← halpha]

/-- Flooring preserves fixed-factor growth once the real scale exceeds two. -/
theorem sampleCount_fixed_factor_bounds {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6)
    (hlarge : 2 ≤ realSampleSize γ r b q) :
    ((giraudinPrimeConstant : ℝ)^51620 / 2) * (r : ℝ)^(giraudinAlpha γ) ≤
        (sampleCount γ r b q : ℝ) ∧
      (sampleCount γ r b q : ℝ) ≤
        Real.sqrt (3 * 2^12 * (2 * (giraudinPrimeConstant : ℝ))^103240) *
          (r : ℝ)^(giraudinAlpha γ) := by
  have hreal := realSampleSize_fixed_factor_bounds (γ := γ) hr hb hbl hbu hqlo hqhi
  have hfloor := sampleCount_floor_bounds (γ := γ) (r := r) (b := b) (q := q) (by omega) hb
  have hhalf := sampleCount_half_lower (r := r) (b := b) (by omega) hb hlarge
  constructor
  · calc
      ((giraudinPrimeConstant : ℝ)^51620 / 2) * (r : ℝ)^(giraudinAlpha γ) ≤
          realSampleSize γ r b q / 2 := by nlinarith [hreal.1]
      _ ≤ (sampleCount γ r b q : ℝ) := hhalf
  · exact le_trans hfloor.1 hreal.2

/-- The constant in the exact volume lower bound is already enough to make
the real sample scale at least two throughout the admissible parameter range. -/
theorem realSampleSize_ge_two {r b q : ℕ} (hγ : 0 ≤ γ)
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    2 ≤ realSampleSize γ r b q := by
  have hX := giraudin_volume_cutoff_prime_power_bounds (by omega) hb hbl hbu hqlo hqhi
  have hpc : (4 : ℝ) ≤ giraudinPrimeConstant := by
    norm_num [giraudinPrimeConstant]
  have hCpow' : (giraudinPrimeConstant : ℝ) ≤
      (giraudinPrimeConstant : ℝ)^103240 :=
    le_self_pow₀ (by linarith) (by norm_num : 103240 ≠ 0)
  have hCpow : (4 : ℝ) ≤ (giraudinPrimeConstant : ℝ)^103240 :=
    hpc.trans hCpow'
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr708 : (1 : ℝ) ≤ (r : ℝ)^619515 := one_le_pow₀ hrR
  have hvol : 4 ≤ (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by
    have hmul := mul_le_mul hCpow hr708 (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    nlinarith [hX.1]
  have hgamma : 0 ≤ 2 * γ := by positivity
  have hrpow : (1 : ℝ) ≤ (r : ℝ)^(2 * γ) := Real.one_le_rpow hrR hgamma
  have hsq := realSampleSize_sq_rpow (γ := γ) (r := r) (b := b) (q := q) (by omega) hb
  have hsq4 : 4 ≤ realSampleSize γ r b q ^ 2 := by
    rw [hsq]
    calc
      4 = 1 * 4 := by ring
      _ ≤ (r : ℝ)^(2 * γ) *
          ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) :=
        mul_le_mul hrpow hvol (by norm_num) (by positivity)
      _ = (r : ℝ)^(2 * γ) *
          (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by ring
  have hnonneg : 0 ≤ realSampleSize γ r b q := by
    unfold realSampleSize
    positivity
  nlinarith

#print axioms main_modulus_volume_exponent_identity
#print axioms giraudin_r_times_b_sixth_power_bounds
#print axioms volume_cutoff_ratio_bounds
#print axioms giraudin_volume_cutoff_prime_power_bounds

end
end Heilbronn.Giraudin


