-- Prove2me | Definitions.hex_e9.hex_6b.Def_HeilGiraudinScales
-- name    : HeilGiraudinScales
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:29:36.814834+00:00
-- url     : https://prove2.me/theorems/e96b45db-c45e-547f-8ec8-754c1ae5d355
-- title:
--   Heilbronn Giraudin module GiraudinScales
-- statement:
--   Module `GiraudinScales` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinScales.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_31.hex_75.Def_HeilGiraudinPrimeParameters
import Definitions.hex_ac.hex_17.Def_HeilGiraudinBadLifts
import Definitions.hex_2b.hex_8d.Def_HeilGiraudinFiveOne
import Definitions.hex_7a.hex_3d.Def_HeilInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact lift multiplicities and asymptotic sample sizes for §6. -/
namespace Heilbronn.Giraudin

noncomputable section
open Filter
open scoped Topology
open Heilbronn.Interpolation

set_option exponentiation.threshold 1000000
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def liftMultiplicity (r b q : ℕ) : ℕ := r ^ 3358 * b ^ 3358 * q^3

def liftBoxSize (r b q : ℕ) : ℕ := liftMultiplicity r b q * (giraudinMainModulus r b * q)

def cutoff (r b : ℕ) : ℤ := ((r : ℤ) * b)^1259 / 2

def realSampleSize (γ : ℝ) (r b q : ℕ) : ℝ :=
  (r : ℝ)^γ * Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ))

def sampleCount (γ : ℝ) (r b q : ℕ) : ℕ := Nat.floor (realSampleSize γ r b q)

variable {γ : ℝ}

/-- Expanded lift volume: the fixed powers expose the degree used in the
prime-parameter cardinality exponent calculation. -/
theorem liftBoxSize_expanded (r b q : ℕ) :
    liftBoxSize r b q = r^4618 * b^4617 * q^4 := by
  simp [liftBoxSize, liftMultiplicity, giraudinMainModulus]
  ring

#print axioms liftBoxSize_expanded

/-- Any fixed positive power of `log` is negligible against every positive
power of the parameter. This is the analytic input for the triple-deletion
term's eventual smallness. -/
theorem log_sq_div_rpow_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => Real.log x ^ (2 : ℝ) / x ^ ε) atTop (𝓝 0) := by
  exact (isLittleO_log_rpow_rpow_atTop 2 hε).tendsto_div_nhds_zero

/-- The same logarithmic-square decay remains valid when its argument is any
fixed positive power of the parameter, with the matching powered denominator.
This is the form needed after the polynomial majorant for the lift size. -/
theorem log_poly_sq_decay {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    Tendsto (fun x : ℝ =>
      Real.log (2 * x ^ K) ^ (2 : ℝ) / (2 * x ^ K) ^ (ε / K)) atTop (𝓝 0) := by
  have hz : Tendsto (fun x : ℝ => 2 * x ^ K) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_rpow_atTop hK)
  have hdecay := log_sq_div_rpow_tendsto_zero (div_pos hε hK)
  simpa only [Function.comp_def] using hdecay.comp hz

/-- Polynomial-log growth is negligible relative to the original parameter's
positive power, the form needed after normalizing the triple-loss term. -/
theorem log_poly_sq_div_parameter_tendsto_zero {K ε : ℝ}
    (hK : 0 < K) (hε : 0 < ε) :
    Tendsto (fun x : ℝ => Real.log (2 * x ^ K) ^ (2 : ℝ) / x ^ ε) atTop (𝓝 0) := by
  have hdecay := log_poly_sq_decay hK hε
  have hconst : Tendsto (fun _ : ℝ => (2 : ℝ) ^ (ε / K)) atTop (𝓝 ((2 : ℝ) ^ (ε / K))) := tendsto_const_nhds
  have hmul := hconst.mul hdecay
  have hevent :
      (fun x : ℝ => Real.log (2 * x ^ K) ^ (2 : ℝ) / x ^ ε) =ᶠ[atTop]
      (fun x => (2 : ℝ) ^ (ε / K) *
        (Real.log (2 * x ^ K) ^ (2 : ℝ) / (2 * x ^ K) ^ (ε / K))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hp : (2 * x ^ K) ^ (ε / K) =
        (2 : ℝ) ^ (ε / K) * x ^ ε := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx.le]
      rw [mul_div_cancel₀ ε hK.ne']
    rw [hp]
    field_simp
  simpa using hmul.congr' hevent.symm

/-- The polynomial-log term in the triple deletion bound tends to zero after
multiplication by the exponent loss `r^(2γ-2)`, whenever `γ < 1`. -/
theorem log_poly_sq_times_gamma_loss_tendsto_zero {K γ : ℝ}
    (hK : 0 < K) (hγ : γ < 1) :
    Tendsto (fun x : ℝ =>
      Real.log (2 * x ^ K) ^ (2 : ℝ) * x ^ (2 * γ - 2)) atTop (𝓝 0) := by
  let ε : ℝ := 2 - 2 * γ
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hdecay := log_poly_sq_div_parameter_tendsto_zero hK hε
  have hevent : (fun x : ℝ =>
      Real.log (2 * x ^ K) ^ (2 : ℝ) * x ^ (2 * γ - 2)) =ᶠ[atTop]
      (fun x => Real.log (2 * x ^ K) ^ (2 : ℝ) / x ^ ε) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hexp : 2 * γ - 2 = -ε := by dsimp [ε]; ring
    rw [hexp, Real.rpow_neg hx.le]
    simp [div_eq_mul_inv, mul_comm]
  exact hdecay.congr' hevent.symm

/-- Lower and upper bounds for the rounded determinant threshold. -/
theorem cutoff_bounds {r b : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) :
    ((r : ℝ) * b)^1259 / 3 ≤ (cutoff r b : ℝ) ∧
    (cutoff r b : ℝ) ≤ ((r : ℝ) * b)^1259 / 2 := by
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hz : (2 : ℤ) ≤ (r * (b : ℤ))^1259 := by
    calc
      (2 : ℤ) ≤ (r : ℤ) * b := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hb')]
      _ ≤ _ := by
        nth_rw 1 [← pow_one ((r : ℤ) * b)]
        exact pow_le_pow_right₀ (by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hb')]) (by decide)
  have hu : 2 * cutoff r b ≤ ((r : ℤ) * b)^1259 := by unfold cutoff; omega
  have hl : ((r : ℤ) * b)^1259 ≤ 3 * cutoff r b := by unfold cutoff; omega
  have hu' : 2 * (cutoff r b : ℝ) ≤ ((r : ℝ) * b)^1259 := by exact_mod_cast hu
  have hl' : ((r : ℝ) * b)^1259 ≤ 3 * (cutoff r b : ℝ) := by exact_mod_cast hl
  constructor <;> linarith

/-- The square of the real sample scale is exactly the exponent scale used in
Giraudin's deletion argument. Keeping this identity explicit avoids silently
replacing the rounded cutoff by its unrounded proxy. -/
theorem realSampleSize_sq {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) :
    realSampleSize γ r b q ^ 2 =
      ((r : ℝ)^γ)^2 *
        (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by
  have hcutlb := (cutoff_bounds hr hb).1
  have hcut : 0 < (cutoff r b : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < ((r : ℝ) * b)^1259 / 3) hcutlb
  have hN : 0 ≤ (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by positivity
  unfold realSampleSize
  rw [mul_pow, Real.sq_sqrt hN]
  ring

/-- Rewrite the square of the sample scale in the exponent form used by the
triple-deletion estimate. -/
theorem realSampleSize_sq_rpow {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) :
    realSampleSize γ r b q ^ 2 =
      (r : ℝ)^(2 * γ) *
        (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by
  rw [realSampleSize_sq hr hb]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
  have hpow : ((r : ℝ)^γ)^2 = (r : ℝ)^(2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    congr 1
    ring
  rw [hpow]


/-- The sampling scale is nontrivial for every admissible integral parameter
triple; this discharges the floor-positivity side condition in the deletion
bounds. -/
theorem realSampleSize_ge_one {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hq : 1 ≤ q) (hγ : 0 ≤ γ) : 1 ≤ realSampleSize γ r b q := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hgamma : 0 ≤ 2 * γ := by positivity
  have hrpow : 1 ≤ (r : ℝ)^(2 * γ) :=
    Real.one_le_rpow hrR hgamma
  have hmod : (giraudinMainModulus r b : ℝ) =
      (r : ℝ) * ((r : ℝ) * b)^1259 := by simp [giraudinMainModulus]
  have hmodpos : 0 < giraudinMainModulus r b := by
    unfold giraudinMainModulus
    positivity
  have hqpos : 0 < q := by omega
  have hmultpos : 0 < liftMultiplicity r b q := by
    unfold liftMultiplicity
    positivity
  have hboxNat : giraudinMainModulus r b ≤ liftBoxSize r b q := by
    unfold liftBoxSize
    calc
      giraudinMainModulus r b ≤ giraudinMainModulus r b * q :=
        Nat.le_mul_of_pos_right _ hqpos
      _ ≤ liftMultiplicity r b q * (giraudinMainModulus r b * q) :=
        Nat.le_mul_of_pos_left _ hmultpos
  have hcutmod : (cutoff r b : ℝ) ≤ (giraudinMainModulus r b : ℝ) := by
    rw [hmod]
    have hupper := (cutoff_bounds hr hb).2
    have hB : 0 ≤ (r : ℝ) * b := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (sq_nonneg ((r : ℝ) * b))]
  have hcutbox : (cutoff r b : ℝ) ≤ (liftBoxSize r b q : ℝ) :=
    hcutmod.trans (by exact_mod_cast hboxNat)
  have hbox1 : 1 ≤ (liftBoxSize r b q : ℝ) := by
    have : 1 ≤ (giraudinMainModulus r b : ℝ) := by exact_mod_cast (by omega : 1 ≤ giraudinMainModulus r b)
    exact this.trans (by exact_mod_cast hboxNat)
  have hbox3 : (liftBoxSize r b q : ℝ) ≤ (liftBoxSize r b q : ℝ)^3 := by
    have hx2 : (liftBoxSize r b q : ℝ) ≤ (liftBoxSize r b q : ℝ)^2 := by
      nlinarith [sq_nonneg ((liftBoxSize r b q : ℝ) - 1)]
    calc
      (liftBoxSize r b q : ℝ) ≤ (liftBoxSize r b q : ℝ)^2 := hx2
      _ ≤ (liftBoxSize r b q : ℝ)^3 := by
        have hx : 0 ≤ (liftBoxSize r b q : ℝ)^2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hbox1 hx]
  have hratio : 1 ≤ (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by
    have hτ : 0 < (cutoff r b : ℝ) := lt_of_lt_of_le (by positivity) (cutoff_bounds hr hb).1
    rw [le_div_iff₀ hτ]
    rw [one_mul]
    exact hcutbox.trans hbox3
  have hsq : 1 ≤ realSampleSize γ r b q ^ 2 := by
    rw [realSampleSize_sq_rpow hr hb]
    calc
      1 = 1 * 1 := by ring
      _ ≤ (r : ℝ)^(2 * γ) *
          ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) :=
        mul_le_mul hrpow hratio (by positivity) (by positivity)
      _ = (r : ℝ)^(2 * γ) *
          (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by ring
  have hsq' : 1 ≤ (r : ℝ)^(2 * γ) *
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by
    simpa only [realSampleSize_sq_rpow hr hb] using hsq
  have hrpow0 : 0 ≤ (r : ℝ)^γ := Real.rpow_nonneg (by positivity) _
  have hnonneg : 0 ≤ realSampleSize γ r b q := by
    unfold realSampleSize
    exact mul_nonneg hrpow0 (Real.sqrt_nonneg _)
  nlinarith

/-- Any nonnegative retained count no larger than the real sample scale
inherits the exact quadratic bound needed by the triple-loss estimate. -/
theorem retained_count_sq_le_scale {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ realSampleSize γ r b q) :
    m^2 ≤ (r : ℝ)^(2 * γ) *
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by
  calc
    m^2 ≤ realSampleSize γ r b q ^ 2 := by nlinarith
    _ = _ := realSampleSize_sq_rpow hr hb

/-- The chosen integer sample count is the exact floor of the real scale. -/
theorem sampleCount_floor_bounds {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) :
    (sampleCount γ r b q : ℝ) ≤ realSampleSize γ r b q ∧
      realSampleSize γ r b q < (sampleCount γ r b q : ℝ) + 1 := by
  have hS : 0 ≤ realSampleSize γ r b q := by
    unfold realSampleSize
    have hτ : 0 < (cutoff r b : ℝ) :=
      lt_of_lt_of_le (by positivity) (cutoff_bounds hr hb).1
    positivity
  exact ⟨Nat.floor_le hS, Nat.lt_floor_add_one _⟩

/-- If the real sample scale is at least one, its floor is positive. -/
theorem sampleCount_pos {r b q : ℕ}
    (hlarge : 1 ≤ realSampleSize γ r b q) : 0 < sampleCount γ r b q := by
  apply (Nat.le_floor_iff (by positivity : 0 ≤ realSampleSize γ r b q)).2
  exact_mod_cast hlarge

/-- Once the real sample scale is at least two, flooring loses at most a
factor of two. This gives a convenient lower bound for the configuration size. -/
theorem sampleCount_half_lower {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hlarge : 2 ≤ realSampleSize γ r b q) :
    realSampleSize γ r b q / 2 ≤ (sampleCount γ r b q : ℝ) := by
  have hf := sampleCount_floor_bounds (γ := γ) (r := r) (b := b) (q := q) hr hb
  have hmpos : 0 < sampleCount γ r b q :=
    sampleCount_pos (by linarith [hf.1])
  have hmcast : (1 : ℝ) ≤ (sampleCount γ r b q : ℝ) := by exact_mod_cast hmpos
  linarith [hf.2]

/-- A sample count at least half the real scale is large enough for the
reciprocal-square area conversion, with the rounded cutoff retained exactly. -/
theorem sample_count_scale_bound {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    {n : ℝ} (hn : realSampleSize γ r b q ≤ 2 * n) :
    ((r : ℝ)^γ)^2 * (liftBoxSize r b q : ℝ)^3 /
        (cutoff r b : ℝ) ≤ 4 * n^2 := by
  have hs : 0 ≤ realSampleSize γ r b q := by
    unfold realSampleSize
    positivity
  have hn' : 0 ≤ n := by nlinarith
  rw [← realSampleSize_sq hr hb]
  nlinarith


/-- The exact floored sample has enough cardinality for the reciprocal-square
area conversion: its attained area bound dominates the prime-parameter form
required by interpolation. -/
theorem giraudin_floor_area_bound {r b q : ℕ} (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hq : 1 ≤ q) (hmpos : 0 < sampleCount γ r b q) :
    (r : ℝ)^(2 * γ) /
        (64 * (sampleCount γ r b q : ℝ)^2) ≤
      (cutoff r b : ℝ) /
        (16 * (liftBoxSize r b q : ℝ)^3) := by
  have hr2 : 2 ≤ r := by omega
  have hf := sampleCount_floor_bounds (γ := γ) (r := r) (b := b) (q := q) hr2 hb
  have hmcast : (1 : ℝ) ≤ (sampleCount γ r b q : ℝ) := by exact_mod_cast hmpos
  have hscale := sample_count_scale_bound hr2 hb (n := (sampleCount γ r b q : ℝ))
    (by linarith [hf.2])
  have hτ : 0 < (cutoff r b : ℝ) :=
    lt_of_lt_of_le (by positivity) (cutoff_bounds hr2 hb).1
  have hN : 0 < (liftBoxSize r b q : ℝ) := by
    unfold liftBoxSize liftMultiplicity giraudinMainModulus
    positivity
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hpow : ((r : ℝ)^γ)^2 = (r : ℝ)^(2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    congr 1
    ring
  rw [hpow] at hscale
  have hmposR : (0 : ℝ) < (sampleCount γ r b q : ℝ) := by
    exact_mod_cast hmpos
  rw [div_le_div_iff₀ (by positivity : 0 < 64 * (sampleCount γ r b q : ℝ)^2)
    (by positivity : 0 < 16 * (liftBoxSize r b q : ℝ)^3)]
  rw [div_le_iff₀ hτ] at hscale
  nlinarith [hscale]

/-- The main modulus divided by the rounded determinant cutoff is at most
`3r`, as used in the deletion estimate. -/
theorem modulus_div_cutoff_le_three_mul_r {r b : ℕ}
    (hr : 2 ≤ r) (hb : 1 ≤ b) :
    (giraudinMainModulus r b : ℝ) / (cutoff r b : ℝ) ≤ 3 * (r : ℝ) := by
  have hcutpos : 0 < (cutoff r b : ℝ) :=
    lt_of_lt_of_le (by positivity) (cutoff_bounds hr hb).1
  rw [div_le_iff₀ hcutpos]
  have hlow := (cutoff_bounds hr hb).1
  have hm : (giraudinMainModulus r b : ℝ) =
      (r : ℝ) * ((r : ℝ) * b) ^ 1259 := by
    simp [giraudinMainModulus]
  rw [hm]
  have hmul := mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ 3 * (r : ℝ) by positivity)
  nlinarith [hmul]

/-- The determinant interval lies strictly inside a period and is smaller than the slab prime. -/
theorem cutoff_window {r b q : ℕ} (hr : 2 ≤ r) (hb : 0 < b)
    (hparam : giraudinMainModulus r b ^ 6 < q) :
    0 < cutoff r b ∧ 2 * cutoff r b < (giraudinMainModulus r b : ℤ) ∧ cutoff r b < (q : ℤ) := by
  let B := (r : ℤ) * b
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hB : 0 < B := by dsimp [B]; positivity
  have ht : 0 < cutoff r b := by
    have hh := (cutoff_bounds hr hb).1
    have ht' : (0 : ℝ) < (cutoff r b : ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast ht'
  have hh : 2 * cutoff r b < (giraudinMainModulus r b : ℤ) := by
    have hle : 2 * cutoff r b ≤ B^1259 := by dsimp [B, cutoff]; omega
    have hstrict : B^1259 < (r : ℤ) * B^1259 := by nlinarith [pow_pos hB 1259]
    simpa only [giraudinMainModulus, Nat.cast_mul, Nat.cast_pow, B] using hle.trans_lt hstrict
  have hq' : giraudinMainModulus r b < q := by
    have hm : 0 < giraudinMainModulus r b := by unfold giraudinMainModulus; positivity
    exact (Nat.le_self_pow (show 6 ≠ 0 by decide) _).trans_lt hparam
  have hqz : (giraudinMainModulus r b : ℤ) < q := by exact_mod_cast hq'
  exact ⟨ht, hh, by omega⟩

def baseConstant : ℝ := 600 * 1260^2 * (4800 * 1260^2)

theorem base_bounds {r b : ℕ} (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    (r : ℝ)^6 ≤ (r : ℝ) * b ∧ (r : ℝ) * b ≤ (2 * baseConstant) * (r : ℝ)^6 := by
  have hz : (giraudinPrimeSearchBound r : ℝ) = baseConstant * (r : ℝ)^5 := by
    unfold giraudinPrimeSearchBound giraudinRowWidth baseConstant
    push_cast
    ring
  have hlo' : (giraudinPrimeSearchBound r : ℝ) ≤ b := by exact_mod_cast hlo.le
  have hhi' : (b : ℝ) ≤ 2 * (giraudinPrimeSearchBound r : ℝ) := by exact_mod_cast hhi
  rw [hz] at hlo' hhi'
  constructor
  · have hb' : (r : ℝ)^5 ≤ b := by
      refine le_trans ?_ hlo'
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ baseConstant by norm_num [baseConstant]) (by positivity : 0 ≤ (r : ℝ)^5)
    calc
      (r : ℝ)^6 = (r : ℝ) * (r : ℝ)^5 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (r : ℝ) * (2 * (baseConstant * (r : ℝ)^5)) := by gcongr
      _ = _ := by ring

/-- The lift-size identity avoids division in `ℕ`. The lift box is the
paper's `(h q)^4 / B^419`, here divided once more by `r^3` (the unit excess
integers in the exponent grid leave exactly this slack). -/
theorem scale_identity (r b q : ℕ) :
    (liftBoxSize r b q : ℝ) * ((r : ℝ) * b)^419 * (r : ℝ)^3 =
      ((giraudinMainModulus r b : ℝ) * q)^4 := by
  simp only [liftBoxSize, liftMultiplicity, giraudinMainModulus, Nat.cast_mul, Nat.cast_pow]
  ring

/-- Cubing the exact lift-size identity gives the exponent combination
that cancels the pair-collision denominator. -/
theorem scale_identity_cube (r b q : ℕ) :
    (liftBoxSize r b q : ℝ)^3 * ((r : ℝ) * b)^1257 * (r : ℝ)^9 =
      ((giraudinMainModulus r b : ℝ) * q)^12 := by
  have h := scale_identity r b q
  calc
    _ = ((liftBoxSize r b q : ℝ) * ((r : ℝ) * b)^419 * (r : ℝ)^3)^3 := by ring
    _ = (((giraudinMainModulus r b : ℝ) * q)^4)^3 := by rw [h]
    _ = _ := by rw [← pow_mul]

set_option maxRecDepth 30000
/-- The square of the normalized pair-collision scale is at most
`3/(r b)^2`, using the cutoff's floor-safe lower bound. -/
theorem pair_collision_scale_square_le {r b q : ℕ}
    (hr : 2 ≤ r) (hb : 1 ≤ b) :
    ((giraudinMainModulus r b : ℝ) * q)^12 * ((r : ℝ) * b)^2 ≤
      3 * (r : ℝ)^9 * (liftBoxSize r b q : ℝ)^3 * (cutoff r b : ℝ) := by
  have hscale := scale_identity_cube r b q
  have hcut := (cutoff_bounds hr hb).1
  have hnonneg : 0 ≤ 3 * (r : ℝ)^9 * (liftBoxSize r b q : ℝ)^3 := by positivity
  calc
    _ = ((liftBoxSize r b q : ℝ)^3 * ((r : ℝ) * b)^1257 * (r : ℝ)^9) *
        ((r : ℝ) * b)^2 := by rw [hscale]
    _ = (3 * (r : ℝ)^9 * (liftBoxSize r b q : ℝ)^3) *
        (((r : ℝ) * b)^1257 * ((r : ℝ) * b)^2) / 3 := by ring
    _ ≤ (3 * (r : ℝ)^9 * (liftBoxSize r b q : ℝ)^3) * (cutoff r b : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hcut
        (show 0 ≤ 3 * (r : ℝ)^9 * (liftBoxSize r b q : ℝ)^3 by positivity)
      nlinarith [hmul]
    _ = 3 * (r : ℝ)^9 * (liftBoxSize r b q : ℝ)^3 * (cutoff r b : ℝ) := by ring

/-- The pair-collision probability, multiplied by the real sample size, is
controlled by the reciprocal base scale. This is the first deletion term in
Giraudin's asymptotic estimate. -/
theorem sample_pair_loss_square_le {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hq : 0 < q) :
    (realSampleSize γ r b q *
      ((giraudinMainModulus r b : ℝ) * q)^6 /
        (liftBoxSize r b q : ℝ)^3)^2 ≤
      3 * (r : ℝ)^9 * ((r : ℝ)^γ)^2 / ((r : ℝ) * b)^2 := by
  let R : ℝ := (r : ℝ)^γ
  let X : ℝ := ((giraudinMainModulus r b : ℝ) * q)^6
  let Y : ℝ := (liftBoxSize r b q : ℝ)^3
  let B : ℝ := (r : ℝ) * b
  have hcutlb := (cutoff_bounds hr hb).1
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbase : 0 < (r : ℝ) * b := mul_pos hrpos hbpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hτ : 0 < (cutoff r b : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < ((r : ℝ) * b)^1259 / 3) hcutlb
  have hY : 0 < Y := by
    dsimp [Y, liftBoxSize, liftMultiplicity, giraudinMainModulus]
    positivity
  have hB : 0 < B := by dsimp [B]; exact mul_pos hrpos hbpos
  have hpair := pair_collision_scale_square_le (q := q) hr hb
  have hcross :
      (realSampleSize γ r b q * X)^2 * B^2 ≤ 3 * (r : ℝ)^9 * R^2 * Y^2 := by
    have hpair' : X^2 * B^2 ≤ 3 * (r : ℝ)^9 * Y * (cutoff r b : ℝ) := by
      dsimp [X, B, Y]
      convert hpair using 1; ring_nf
    have hfactor : 0 ≤ R^2 * Y / (cutoff r b : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpair' hfactor
    calc
      (realSampleSize γ r b q * X)^2 * B^2 =
          (realSampleSize γ r b q)^2 * (X^2 * B^2) := by ring
      _ = (R^2 * Y / (cutoff r b : ℝ)) * (X^2 * B^2) := by
        rw [realSampleSize_sq hr hb]
      _ ≤ (R^2 * Y / (cutoff r b : ℝ)) *
          (3 * (r : ℝ)^9 * Y * (cutoff r b : ℝ)) := hmul
      _ = 3 * (r : ℝ)^9 * R^2 * Y^2 := by field_simp
  rw [div_pow]
  rw [div_le_div_iff₀ (sq_pos_of_pos hY) (sq_pos_of_pos hB)]
  exact hcross

/-- The pair-deletion contribution per retained point is at most a constant
multiple of `r^γ/(r b)`, provided the retained size is no larger than the real
sample scale. This turns the squared pair-collision scale estimate into the
first term of the asymptotic alteration budget. -/
theorem pair_loss_per_point_bound {r b q : ℕ} {m : ℝ}
    (hr : 2 ≤ r) (hb : 1 ≤ b) (hq : 0 < q)
    (hm : m ≤ realSampleSize γ r b q) :
    16 * m * (((giraudinMainModulus r b : ℝ) * q)^6 /
      (liftBoxSize r b q : ℝ)^3) ≤
      16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) := by
  let S := realSampleSize γ r b q
  let X := ((giraudinMainModulus r b : ℝ) * q)^6 /
    (liftBoxSize r b q : ℝ)^3
  let R := (r : ℝ)^γ
  let B := (r : ℝ) * b
  have hpair := sample_pair_loss_square_le (γ := γ) hr hb hq
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hS : 0 ≤ S := by
    dsimp [S, realSampleSize]
    have hτ : 0 < (cutoff r b : ℝ) :=
      lt_of_lt_of_le (by positivity) (cutoff_bounds hr (by omega)).1
    positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : 0 < B := by
    dsimp [B]
    exact mul_pos (by positivity : (0 : ℝ) < (r : ℝ)) (by exact_mod_cast (by omega : 0 < b))
  have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hroot : (Real.sqrt 3 * R * (r : ℝ)^(9/2 : ℝ) / B)^2 = 3 * (r : ℝ)^9 * R^2 / B^2 := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hpow : ((r : ℝ)^(9/2 : ℝ))^2 = (r : ℝ)^9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
      norm_num
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hpow]
  have hupper : S * X ≤ Real.sqrt 3 * R * (r : ℝ)^(9/2 : ℝ) / B := by
    have hpair' : (S * X)^2 ≤ (Real.sqrt 3 * R * (r : ℝ)^(9/2 : ℝ) / B)^2 := by
      have hpair'' : (S * X)^2 ≤ 3 * (r : ℝ)^9 * R^2 / B^2 := by
        simpa [S, X, R, B, mul_div_assoc] using hpair
      calc
        (S * X)^2 ≤ 3 * (r : ℝ)^9 * R^2 / B^2 := hpair''
        _ = (Real.sqrt 3 * R * (r : ℝ)^(9/2 : ℝ) / B)^2 := hroot.symm
    have hleft : 0 ≤ S * X := mul_nonneg hS hX
    have hright : 0 ≤ Real.sqrt 3 * R * (r : ℝ)^(9/2 : ℝ) / B := by positivity
    nlinarith
  have hmul : m * X ≤ S * X := mul_le_mul_of_nonneg_right hm hX
  dsimp [S, X, R, B] at hupper hmul ⊢
  calc
    16 * m * (((giraudinMainModulus r b : ℝ) * q)^6 /
        (liftBoxSize r b q : ℝ)^3) = 16 * (m * X) := by ring
    _ ≤ 16 * (S * X) := mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ ≤ 16 * (Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b)) := by
      exact mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = 16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) := by ring

/-- The number of pairs among `2m` sampled indices, normalized by `m`,
is at most `2m`. -/
theorem choose_two_mul_two_div_le (m : ℕ) (hm : 0 < m) :
    (Nat.choose (2 * m) 2 : ℝ) / m ≤ 2 * (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (Nat.choose (2 * m) 2 : ℝ) ≤ ((2 * (m : ℝ))^2) / 2 := by
    have h := Nat.choose_le_pow_div (α := ℝ) 2 (2 * m)
    norm_num [Nat.factorial] at h
    simpa using h
  rw [div_le_iff₀ hm']
  nlinarith [hc]

/-- The number of triples among `2m` sampled indices, normalized by `m`,
is bounded by `(4/3)m²`; this is the elementary combinatorial factor in the
expected triple-deletion estimate. -/
theorem choose_two_mul_three_div_le (m : ℕ) (hm : 0 < m) :
    (Nat.choose (2 * m) 3 : ℝ) / m ≤ (4 / 3 : ℝ) * (m : ℝ)^2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (Nat.choose (2 * m) 3 : ℝ) ≤ ((2 * (m : ℝ))^3) / 6 := by
    have h := Nat.choose_le_pow_div (α := ℝ) 3 (2 * m)
    norm_num [Nat.factorial] at h
    simpa using h
  rw [div_le_iff₀ hm']
  nlinarith [hc]

/-- The actual pair-collision contribution from the `choose(2m,2)` sampled
pairs, divided by the retained size, is controlled by the scale estimate. -/
theorem pair_deletion_budget_per_point_bound {r b q m : ℕ}
    (hr : 2 ≤ r) (hb : 1 ≤ b) (hq : 0 < q) (hm : 0 < m)
    (hsize : (m : ℝ) ≤ realSampleSize γ r b q) :
    (Nat.choose (2 * m) 2 : ℝ) / m *
        (8 * ((giraudinMainModulus r b : ℝ) * q)^6 /
          (liftBoxSize r b q : ℝ)^3) ≤
      16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) := by
  have hc := choose_two_mul_two_div_le m hm
  have hX : 0 ≤ 8 * ((giraudinMainModulus r b : ℝ) * q)^6 /
      (liftBoxSize r b q : ℝ)^3 := by positivity
  calc
    _ ≤ (2 * (m : ℝ)) *
        (8 * ((giraudinMainModulus r b : ℝ) * q)^6 /
          (liftBoxSize r b q : ℝ)^3) :=
      mul_le_mul_of_nonneg_right hc hX
    _ = 16 * (m : ℝ) *
        (((giraudinMainModulus r b : ℝ) * q)^6 /
          (liftBoxSize r b q : ℝ)^3) := by ring
    _ ≤ _ := pair_loss_per_point_bound hr hb hq hsize

/-- Normalize the triple-deletion term by the number of retained points. The
sample-scale square and the rounded-cutoff estimate cancel the lift volume,
leaving only the logarithmic factor times `r^(2γ-2)`. The binomial estimate
is kept as an explicit hypothesis so the integer rounding step can be supplied
separately at the family-construction site. -/
theorem normalized_triple_loss_bound {r : ℝ} {m N τ h C : ℝ}
    (hr : 0 < r) (hm : 0 < m) (hN : 0 < N) (hτ : 0 < τ)
    (hscale : m^2 ≤ r^(2 * γ) * N^3 / τ)
    (hh : 0 ≤ h) (hcut : h / τ ≤ 3 * r)
    (hC : 0 ≤ C) :
    ((4 / 3 : ℝ) * m^2) *
        (C * Real.log (2 * N)^2 * h / (N^3 * r^3)) ≤
      4 * C * Real.log (2 * N)^2 * (r^(2 * γ) / r^2) := by
  have hlog : 0 ≤ Real.log (2 * N)^2 := sq_nonneg _
  have hfac : 0 ≤ (4 / 3 : ℝ) * C * Real.log (2 * N)^2 := by positivity
  have hscale' : m^2 / (N^3 * r^3) ≤
      r^(2 * γ) / (τ * r^3) := by
    rw [div_le_div_iff₀ (mul_pos (by positivity : 0 < N^3) (pow_pos hr 3))
      (mul_pos hτ (pow_pos hr 3))]
    have hs : m^2 * τ ≤ r^(2 * γ) * N^3 := by
      calc
        m^2 * τ ≤ (r^(2 * γ) * N^3 / τ) * τ :=
          mul_le_mul_of_nonneg_right hscale (le_of_lt hτ)
        _ = r^(2 * γ) * N^3 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ r^3 by positivity)]
  have hcut' : h / τ ≤ 3 * r := hcut
  calc
    ((4 / 3 : ℝ) * m^2) *
        (C * Real.log (2 * N)^2 * h / (N^3 * r^3))
      = ((4 / 3 : ℝ) * C * Real.log (2 * N)^2) *
          (m^2 / (N^3 * r^3)) * h := by field_simp
    _ ≤ ((4 / 3 : ℝ) * C * Real.log (2 * N)^2) *
          (r^(2 * γ) / (τ * r^3)) * h := by
        gcongr
    _ ≤ ((4 / 3 : ℝ) * C * Real.log (2 * N)^2) *
          (r^(2 * γ) / (τ * r^3)) * (3 * r * τ) := by
        have hmul : h ≤ 3 * r * τ := (div_le_iff₀ hτ).mp hcut'
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 4 * C * Real.log (2 * N)^2 *
          (r^(2 * γ) / r^2) := by
        field_simp

/-- Combine the exact triple count with the scale cancellation. Under the
scale and cutoff inequalities, the full triple contribution per retained
point is bounded by the asymptotically vanishing analytic term. -/
theorem triple_deletion_budget_per_point_bound {r : ℝ} {m : ℕ} {N τ h C : ℝ}
    (hr : 0 < r) (hm : 0 < m) (hN : 0 < N) (hτ : 0 < τ)
    (hscale : (m : ℝ)^2 ≤ r^(2 * γ) * N^3 / τ)
    (hh : 0 ≤ h) (hcut : h / τ ≤ 3 * r) (hC : 0 ≤ C) :
    (Nat.choose (2 * m) 3 : ℝ) / m *
        (C * Real.log (2 * N)^2 * h / (N^3 * r^3)) ≤
      4 * C * Real.log (2 * N)^2 * (r^(2 * γ) / r^2) := by
  have hc := choose_two_mul_three_div_le m hm
  have hterm : 0 ≤ C * Real.log (2 * N)^2 * h / (N^3 * r^3) := by positivity
  calc
    _ ≤ ((4 / 3 : ℝ) * (m : ℝ)^2) *
        (C * Real.log (2 * N)^2 * h / (N^3 * r^3)) :=
      mul_le_mul_of_nonneg_right hc hterm
    _ ≤ _ := normalized_triple_loss_bound hr (by exact_mod_cast hm) hN hτ
      hscale hh hcut hC

/-- Instantiate the per-point triple-deletion estimate at Giraudin's exact
cutoff, modulus, and lift size. -/
theorem giraudin_triple_deletion_scale {r b q m : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b) (hq : 0 < q) (hm : 0 < m)
    (hsize : (m : ℝ) ≤ realSampleSize γ r b q)
    (hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2)) :
    (Nat.choose (2 * m) 3 : ℝ) / m *
        ((33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
          (giraudinMainModulus r b : ℝ) /
          ((liftBoxSize r b q : ℝ)^3 * (r : ℝ)^3)) ≤
      4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
        ((r : ℝ)^(2 * γ) / (r : ℝ)^2) := by
  have hr2 : 2 ≤ r := by omega
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr2)
  have hN : 0 < (liftBoxSize r b q : ℝ) := by
    unfold liftBoxSize liftMultiplicity giraudinMainModulus
    positivity
  have hτ : 0 < (cutoff r b : ℝ) :=
    lt_of_lt_of_le (by positivity) (cutoff_bounds hr2 hb).1
  have hscale := retained_count_sq_le_scale hr2 hb
    (show 0 ≤ (m : ℝ) by positivity) hsize
  have hcut := modulus_div_cutoff_le_three_mul_r hr2 hb
  have hh : 0 ≤ (giraudinMainModulus r b : ℝ) := by positivity
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (triple_deletion_budget_per_point_bound hr' hm hN hτ hscale hh hcut hC)

/-- Apply the pair budget estimate to the actual floor sample count. -/
theorem giraudin_floor_pair_deletion_scale {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b) (hq : 0 < q)
    (hlarge : 1 ≤ realSampleSize γ r b q) :
    (Nat.choose (2 * sampleCount γ r b q) 2 : ℝ) / sampleCount γ r b q *
        (8 * ((giraudinMainModulus r b : ℝ) * q)^6 /
          (liftBoxSize r b q : ℝ)^3) ≤
      16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) := by
  have hr2 : 2 ≤ r := by omega
  exact pair_deletion_budget_per_point_bound hr2 hb hq
    (sampleCount_pos hlarge) (sampleCount_floor_bounds hr2 hb).1

/-- Apply the triple budget estimate to the actual floor sample count. -/
theorem giraudin_floor_triple_deletion_scale {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b) (hq : 0 < q)
    (hlarge : 1 ≤ realSampleSize γ r b q)
    (hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2)) :
    (Nat.choose (2 * sampleCount γ r b q) 3 : ℝ) / sampleCount γ r b q *
        ((33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
          (giraudinMainModulus r b : ℝ) /
          ((liftBoxSize r b q : ℝ)^3 * (r : ℝ)^3)) ≤
      4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
        ((r : ℝ)^(2 * γ) / (r : ℝ)^2) := by
  have hr2 : 2 ≤ r := by omega
  exact giraudin_triple_deletion_scale hr hb hq (sampleCount_pos hlarge)
    (sampleCount_floor_bounds hr2 hb).1 hC

/-- The actual floored sample count obeys the complete pair-plus-triple
alteration estimate. This is the single estimate whose right-hand side must
later be shown strictly below the available deletion budget. -/
theorem giraudin_floor_total_deletion_scale {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b) (hq : 0 < q) (hγ : 0 ≤ γ)
    (hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2)) :
    (Nat.choose (2 * sampleCount γ r b q) 2 : ℝ) / sampleCount γ r b q *
        (8 * ((giraudinMainModulus r b : ℝ) * q)^6 /
          (liftBoxSize r b q : ℝ)^3) +
      (Nat.choose (2 * sampleCount γ r b q) 3 : ℝ) / sampleCount γ r b q *
        ((33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
          (giraudinMainModulus r b : ℝ) /
          ((liftBoxSize r b q : ℝ)^3 * (r : ℝ)^3)) ≤
      16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) +
      4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
        ((r : ℝ)^(2 * γ) / (r : ℝ)^2) := by
  have hlarge : 1 ≤ realSampleSize γ r b q := realSampleSize_ge_one
    (by omega) hb (by omega) hγ
  have hp := giraudin_floor_pair_deletion_scale hr hb hq hlarge
  have ht := giraudin_floor_triple_deletion_scale hr hb hq hlarge hC
  linarith

/-- A modest polynomial majorant for bounding the logarithmic factor. -/
theorem box_polynomial_bound {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    (liftBoxSize r b q : ℝ) ≤ (r : ℝ)^3200000 := by
  let B := (r : ℝ) * b
  let h := (giraudinMainModulus r b : ℝ)
  let N := (liftBoxSize r b q : ℝ)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ (r : ℝ) from by positivity)]
  have hc : (2 * baseConstant) ≤ (r : ℝ)^70 := by
    exact (show 2 * baseConstant ≤ (2 : ℝ)^70 by norm_num [baseConstant]).trans (by gcongr)
  have hB' : B ≤ (r : ℝ)^76 := calc
    B ≤ (2 * baseConstant) * (r : ℝ)^6 := (base_bounds hlo hhi).2
    _ ≤ (r : ℝ)^70 * (r : ℝ)^6 := by gcongr
    _ = _ := by ring
  have hrel : h = (r : ℝ) * B^1259 := by simp [h, B]
  have hlarge : h ≤ (r : ℝ)^95685 := calc
    _ = (r : ℝ) * B^1259 := hrel
    _ ≤ (r : ℝ) * ((r : ℝ)^76)^1259 := by gcongr
    _ = _ := by ring
  have hq' : (q : ℝ) ≤ 2 * h^6 := by
    have hhq : (q : ℝ) ≤ ((2 * giraudinMainModulus r b ^ 6 : ℕ) : ℝ) := Nat.cast_le.mpr hqi
    simpa only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hhq
  have hNN : N ≤ (h * (q : ℝ))^4 := calc
    N = N * 1 := by ring
    _ ≤ N * B^419 * (r : ℝ)^3 := by
      have h1 : (1 : ℝ) ≤ B^419 * (r : ℝ)^3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (by linarith [hr'] : (1:ℝ) ≤ (r : ℝ)))
      have hNnn : (0:ℝ) ≤ N := by positivity
      nlinarith [hNnn, h1]
    _ = _ := scale_identity r b q
  calc
    _ ≤ (h * (q : ℝ))^4 := hNN
    _ ≤ (h * (2 * h^6))^4 := by gcongr
    _ = 16 * h^28 := by ring
    _ ≤ (r : ℝ)^4 * ((r : ℝ)^95685)^28 := by
      gcongr
      exact (show (2 : ℝ)^4 = 16 by norm_num) ▸ (pow_le_pow_left₀ (by norm_num) hr' 4)
    _ = (r : ℝ)^2679184 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

/-- The pair-deletion contribution has a uniform polynomial-decay majorant
throughout the chosen Bertrand interval for `b`. -/
theorem pair_budget_polynomial_bound {r b : ℕ}
    (hr : 5 ≤ r) (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) ≤
      16 * Real.sqrt 3 * (r : ℝ)^(γ - 3/2) := by
  have hbounds := base_bounds hlo hhi
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hden : (r : ℝ)^6 ≤ (r : ℝ) * b := hbounds.1
  have hdenpos : 0 < (r : ℝ)^6 := pow_pos hrpos _
  have hnum : 0 ≤ 16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) := by positivity
  calc
    16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) ≤
      16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / (r : ℝ)^6 :=
        div_le_div_of_nonneg_left hnum hdenpos hden
    _ = 16 * Real.sqrt 3 * ((r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / (r : ℝ)^(6 : ℝ)) := by
      rw [show ((r : ℝ)^(6 : ℝ)) = (r : ℝ)^6 by norm_num [Real.rpow_natCast]]
      ring
    _ = 16 * Real.sqrt 3 * (r : ℝ)^(γ - 3/2) := by
      rw [← Real.rpow_add hrpos, ← Real.rpow_sub hrpos]
      congr 2
      ring

/-- The logarithmic factor in the triple-loss estimate is bounded by the
polynomial majorant, once the auxiliary prime is in its Bertrand interval. -/
theorem lift_log_sq_le_polynomial_log {r b q : ℕ}
    (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqi : q ≤ 2 * giraudinMainModulus r b ^ 6) (hq : 0 < q) :
    Real.log (2 * (liftBoxSize r b q : ℝ))^2 ≤
      Real.log (2 * (r : ℝ)^3200000)^2 := by
  have hN := box_polynomial_bound hr hb hlo hhi hqi
  have hNnat : 0 < liftBoxSize r b q := by
    unfold liftBoxSize liftMultiplicity giraudinMainModulus
    positivity
  have hNpos : 0 < (liftBoxSize r b q : ℝ) := by exact_mod_cast hNnat
  have hNone : (1 : ℝ) ≤ (liftBoxSize r b q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hNnat))
  have harg : 2 * (liftBoxSize r b q : ℝ) ≤ 2 * (r : ℝ)^3200000 := by nlinarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (liftBoxSize r b q : ℝ)) harg
  have hleft : 0 ≤ Real.log (2 * (liftBoxSize r b q : ℝ)) :=
    Real.log_nonneg (by nlinarith [hNone])
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrpow : (1 : ℝ) ≤ (r : ℝ)^3200000 := one_le_pow₀ hr'
  have hright : 0 ≤ Real.log (2 * (r : ℝ)^3200000) :=
    Real.log_nonneg (by nlinarith [hrpow])
  nlinarith


/-- The triple-deletion contribution is uniformly majorized by the same
polynomial logarithm for every auxiliary prime in its prescribed range. -/
theorem triple_budget_polynomial_bound {r b q : ℕ}
    (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqi : q ≤ 2 * giraudinMainModulus r b ^ 6) (hq : 0 < q)
    (hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2)) :
    4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
      (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
      ((r : ℝ)^(2 * γ) / (r : ℝ)^2) ≤
    4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
      (Real.log (2 * (r : ℝ)^3200000))^2 *
      (r : ℝ)^(2 * γ - 2) := by
  have hlog := lift_log_sq_le_polynomial_log hr hb hlo hhi hqi hq
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrpow : 0 ≤ (r : ℝ)^(2 * γ) := by positivity
  have hC' : 0 ≤ 4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) := by positivity
  have hlog0 : 0 ≤ Real.log (2 * (r : ℝ)^3200000)^2 := sq_nonneg _
  have hratio : (r : ℝ)^(2 * γ) / (r : ℝ)^2 =
      (r : ℝ)^(2 * γ - 2) := by
    rw [Real.rpow_sub hrpos]
    simp
  rw [hratio]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog hC')
    (Real.rpow_nonneg (le_of_lt hrpos) _)

/-- The explicit sum of the two uniform alteration majorants is eventually
strictly below one; this supplies a parameter-free threshold for the later
prime-family construction. -/
theorem eventually_giraudin_budget_majorant_lt_one (hγ : γ < 1) :
    ∃ R : ℝ, ∀ x : ℝ, R ≤ x →
      16 * Real.sqrt 3 * x^(γ - 3/2) +
        4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          Real.log (2 * x^3200000)^2 * x^(2 * γ - 2) < 1 := by
  have hε : 0 < 3/2 - γ := by linarith
  have hK : 0 < (3200000 : ℝ) := by norm_num
  have hpair0 : Tendsto (fun x : ℝ => x^(-(3/2 - γ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hε
  have hexp : γ - 3/2 = -(3/2 - γ) := by ring
  have hpair' : Tendsto (fun x : ℝ => x^(γ - 3/2)) atTop (𝓝 0) := by
    convert hpair0 using 1
    funext x
    rw [hexp]
  have hconstPair : Tendsto (fun _ : ℝ => 16 * Real.sqrt 3) atTop
      (𝓝 (16 * Real.sqrt 3)) := tendsto_const_nhds
  have hpair := hconstPair.mul hpair'
  have htriple0 := log_poly_sq_times_gamma_loss_tendsto_zero hK hγ
  have hconst : Tendsto (fun _ : ℝ =>
      (4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2))) : ℝ → ℝ)
      atTop (𝓝 (4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)))) := tendsto_const_nhds
  have htriple := hconst.mul htriple0
  have hsum := hpair.add htriple
  have hsum' : Tendsto (fun x : ℝ =>
      16 * Real.sqrt 3 * x^(γ - 3/2) +
        4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          Real.log (2 * x^3200000)^2 * x^(2 * γ - 2)) atTop (𝓝 0) := by
    simpa [mul_assoc] using hsum
  have hevent : ∀ᶠ x : ℝ in atTop,
      16 * Real.sqrt 3 * x^(γ - 3/2) +
        4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          Real.log (2 * x^3200000)^2 * x^(2 * γ - 2) < 1 :=
    hsum'.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨R, hR⟩ := (eventually_atTop.1 hevent)
  exact ⟨R, hR⟩


/-- The strict majorant threshold is uniform over all admissible integer
prime parameters and all auxiliary-prime choices in the proved interval. -/
theorem exists_uniform_giraudin_budget_threshold (hγ : γ < 1)
    (hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2)) :
    ∃ R : ℕ, 5 ≤ R ∧ ∀ r b q : ℕ, R ≤ r →
      giraudinPrimeSearchBound r < b → b ≤ 2 * giraudinPrimeSearchBound r →
      0 < q → q ≤ 2 * giraudinMainModulus r b ^ 6 →
      16 * Real.sqrt 3 * (r : ℝ)^γ * (r : ℝ)^(9/2 : ℝ) / ((r : ℝ) * b) +
        4 * (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          (Real.log (2 * (liftBoxSize r b q : ℝ)))^2 *
          ((r : ℝ)^(2 * γ) / (r : ℝ)^2) < 1 := by
  obtain ⟨R₀, hR₀⟩ := eventually_giraudin_budget_majorant_lt_one hγ
  let R : ℕ := max 5 ⌈R₀⌉₊
  refine ⟨R, le_max_left _ _, ?_⟩
  intro r b q hR hlo hhi hq hqi
  have hreal : R₀ ≤ (r : ℝ) := by
    calc
      R₀ ≤ (⌈R₀⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil R₀
      _ ≤ (R : ℝ) := by exact_mod_cast (Nat.le_max_right 5 ⌈R₀⌉₊)
      _ ≤ r := by exact_mod_cast hR
  have hmajor := hR₀ (r : ℝ) hreal
  have hr5 : 5 ≤ r := by omega
  have hpair := pair_budget_polynomial_bound (γ := γ) hr5 hlo hhi
  have htriple := triple_budget_polynomial_bound (γ := γ) (by omega) (by omega)
    hlo hhi hqi hq hC
  exact (add_le_add hpair htriple).trans_lt (by simpa using hmajor)


end
end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.log_sq_div_rpow_tendsto_zero
#print axioms Heilbronn.Giraudin.log_poly_sq_decay
#print axioms Heilbronn.Giraudin.log_poly_sq_div_parameter_tendsto_zero
#print axioms Heilbronn.Giraudin.log_poly_sq_times_gamma_loss_tendsto_zero


#print axioms Heilbronn.Giraudin.sampleCount_floor_bounds
#print axioms Heilbronn.Giraudin.sampleCount_pos
#print axioms Heilbronn.Giraudin.sampleCount_half_lower
#print axioms Heilbronn.Giraudin.giraudin_floor_area_bound
#print axioms Heilbronn.Giraudin.giraudin_floor_pair_deletion_scale
#print axioms Heilbronn.Giraudin.giraudin_floor_triple_deletion_scale
#print axioms Heilbronn.Giraudin.realSampleSize_sq_rpow
#print axioms Heilbronn.Giraudin.retained_count_sq_le_scale
#print axioms Heilbronn.Giraudin.realSampleSize_sq
#print axioms Heilbronn.Giraudin.sample_count_scale_bound
#print axioms Heilbronn.Giraudin.sample_pair_loss_square_le
#print axioms Heilbronn.Giraudin.pair_loss_per_point_bound
#print axioms Heilbronn.Giraudin.pair_deletion_budget_per_point_bound
#print axioms Heilbronn.Giraudin.choose_two_mul_two_div_le
#print axioms Heilbronn.Giraudin.choose_two_mul_three_div_le
#print axioms Heilbronn.Giraudin.normalized_triple_loss_bound
#print axioms Heilbronn.Giraudin.triple_deletion_budget_per_point_bound
#print axioms Heilbronn.Giraudin.giraudin_triple_deletion_scale
#print axioms Heilbronn.Giraudin.lift_log_sq_le_polynomial_log
#print axioms Heilbronn.Giraudin.modulus_div_cutoff_le_three_mul_r
#print axioms Heilbronn.Giraudin.scale_identity_cube
#print axioms Heilbronn.Giraudin.pair_collision_scale_square_le
#print axioms Heilbronn.Giraudin.pair_budget_polynomial_bound
#print axioms Heilbronn.Giraudin.triple_budget_polynomial_bound
#print axioms Heilbronn.Giraudin.eventually_giraudin_budget_majorant_lt_one
#print axioms Heilbronn.Giraudin.exists_uniform_giraudin_budget_threshold


