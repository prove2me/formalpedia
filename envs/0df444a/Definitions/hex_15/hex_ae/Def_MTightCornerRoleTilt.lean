-- Prove2me | Definitions.hex_15.hex_ae.Def_MTightCornerRoleTilt
-- name    : MTightCornerRoleTilt
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:56:06.70541+00:00
-- url     : https://prove2.me/theorems/15ae7227-199d-5e9f-a724-16fbda8b54af
-- title:
--   Matroid prophet module Submission.TightCorner.RoleTilt
-- statement:
--   Module `Submission.TightCorner.RoleTilt` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/RoleTilt.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_04.hex_22.Def_MTightCornerRecordSignPatterns
import Definitions.hex_f6.hex_98.Def_MTightCornerScalarCertificate

namespace TightCorner

/-- Logarithmic form of the paper's focal-set prefactor estimate (20)–(21). The affine-tail
prefactor with `n` ground labels and `y` focal labels costs at most `u*n + bY*y` in log scale.
This is the scalar estimate needed before integrating the excess tail. -/
theorem recordTail_log_prefactor_bound
    (n y : ℕ) (hy : y ≤ n) (u w v p rho bY alpha : ℝ)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hrho : 0 < rho) (hpr : rho ≤ p) (hp : p ≤ 1)
    (hδρ1 : ((2 / 3 : ℝ) * u * (1 / p - 1) + w) / (1 + u) ≤ 1)
    (halpha : alpha = u - u ^ 2 / 2 + u ^ 3 / 3)
    (hbY : bY = (((2 / 3 : ℝ) * u * (1 / p - 1) + w) / (1 + u) -
        (((2 / 3 : ℝ) * u * (1 / p - 1) + w) / (1 + u)) ^ 2 / 2 +
        (((2 / 3 : ℝ) * u * (1 / p - 1) + w) / (1 + u)) ^ 3 / 3) +
      2 * (v - v ^ 2 / 2 + v ^ 3 / 3)) :
    Real.log ((1 + u) ^ (n - y) *
      (1 + u + (2 / 3 : ℝ) * u * (1 / p - 1) + w) ^ y *
      (1 + v) ^ (2 * y)) ≤ alpha * n + bY * y := by
  have hp0 : 0 < p := lt_of_lt_of_le hrho hpr
  have hA : 0 < 1 + u := by linarith
  have hC : 0 < 1 + v := by linarith
  have hδ : 0 ≤ (2 / 3 : ℝ) * u * (1 / p - 1) + w := by
    have : 0 ≤ 1 / p - 1 := by rw [sub_nonneg]; exact (le_div_iff₀ hp0).2 (by linarith)
    positivity
  have hδρ : 0 ≤ (2 / 3 : ℝ) * u * (1 / p - 1) + w := hδ
  have hinv : 1 / p - 1 ≤ 1 / rho - 1 := by
    have h : 1 / p ≤ 1 / rho := one_div_le_one_div_of_le hrho hpr
    linarith
  let δ : ℝ := (2 / 3 : ℝ) * u * (1 / p - 1) + w
  let δρ : ℝ := (2 / 3 : ℝ) * u * (1 / p - 1) + w
  have hδle : δ ≤ δρ := by dsimp [δ, δρ]; nlinarith [hu, hinv]
  have hB : 0 < 1 + u + δ := by dsimp [δ]; linarith
  have hBsplit : 1 + u + δ = (1 + u) * (1 + δ / (1 + u)) := by
    dsimp [δ]; field_simp
  have hlogA : Real.log (1 + u) ≤ alpha := by
    rw [halpha]
    exact log_one_add_le hu
  have hlogC : Real.log (1 + v) ≤ v - v ^ 2 / 2 + v ^ 3 / 3 :=
    log_one_add_le hv
  have hlogB : Real.log (1 + u + δ) ≤ Real.log (1 + u) +
      (δρ / (1 + u) - (δρ / (1 + u)) ^ 2 / 2 + (δρ / (1 + u)) ^ 3 / 3) := by
    rw [hBsplit, Real.log_mul hA.ne' (by positivity)]
    have hx : 0 ≤ δ / (1 + u) := div_nonneg hδ hA.le
    have hxρ : 0 ≤ δρ / (1 + u) := div_nonneg hδρ hA.le
    have hratio : δ / (1 + u) ≤ δρ / (1 + u) := div_le_div_of_nonneg_right hδle hA.le
    have hcubδ : δ / (1 + u) - (δ / (1 + u)) ^ 2 / 2 + (δ / (1 + u)) ^ 3 / 3 ≤
        δρ / (1 + u) - (δρ / (1 + u)) ^ 2 / 2 + (δρ / (1 + u)) ^ 3 / 3 := by
      apply cub_mono hx
      · exact hδρ1
      · exact hratio
    have hlogδ := log_one_add_le hx
    linarith [hlogδ, hcubδ]
  have hlogB' : Real.log (1 + u + δ) ≤ alpha +
      (δρ / (1 + u) - (δρ / (1 + u)) ^ 2 / 2 + (δρ / (1 + u)) ^ 3 / 3) := by
    linarith [hlogA, hlogB]
  have hlogM : Real.log ((1 + u) ^ (n - y) *
      (1 + u + δ) ^ y * (1 + v) ^ (2 * y)) =
      ((n - y : ℕ) : ℝ) * Real.log (1 + u) +
        (y : ℝ) * Real.log (1 + u + δ) +
        (2 * y : ℕ) * Real.log (1 + v) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  rw [show (1 + u + (2 / 3 : ℝ) * u * (1 / p - 1) + w) = 1 + u + δ by dsimp [δ]; ring,
    hlogM]
  have hny : ((n - y : ℕ) : ℝ) + y = n := by exact_mod_cast Nat.sub_add_cancel hy
  have h2y : ((2 * y : ℕ) : ℝ) = 2 * (y : ℝ) := by norm_num
  rw [h2y]
  calc
    _ ≤ ((n - y : ℕ) : ℝ) * alpha + (y : ℝ) * (alpha +
          (δρ / (1 + u) - (δρ / (1 + u)) ^ 2 / 2 + (δρ / (1 + u)) ^ 3 / 3)) +
          2 * (y : ℝ) * (v - v ^ 2 / 2 + v ^ 3 / 3) := by
      gcongr
    _ = alpha * n + bY * y := by rw [← hny, hbY]; dsimp [δρ]; ring

/-- Instantiation of the focal-set logarithmic prefactor estimate at the record's exact
rational parameter tuple. -/
theorem recordTail_log_prefactor_bound_exact (n y : ℕ) (hy : y ≤ n) :
    Real.log ((1 + (u : ℝ)) ^ (n - y) *
      (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
      (1 + (v : ℝ)) ^ (2 * y)) ≤
      (alpha : ℝ) * n + (bY : ℝ) * y := by
  apply recordTail_log_prefactor_bound n y hy (u : ℝ) (w : ℝ) (v : ℝ)
    (p : ℝ) (p : ℝ) (bY : ℝ) (alpha : ℝ)
  · exact_mod_cast (by norm_num [u])
  · exact_mod_cast (by norm_num [w])
  · exact_mod_cast (by norm_num [v])
  · exact_mod_cast (by norm_num [p])
  · exact le_rfl
  · exact_mod_cast (by norm_num [p, rho, t])
  · norm_num [u, w, rho, p, t]
  · norm_num [alpha, u]
  · norm_num [bY, cub, u, w, v, rho, p, t]

/-- The exact record prefactor combined with the certified decay rate gives the exponential
log-tail bound used in resource accounting. -/
theorem recordTail_log_decay_bound_exact (n y x : ℕ) (hy : y ≤ n) :
    Real.log ((p : ℝ) ^ x *
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
        (1 + (v : ℝ)) ^ (2 * y))) ≤
      -(d : ℝ) * x + (alpha : ℝ) * n + (bY : ℝ) * y := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (by norm_num [p, rho, t])
  have hu : 0 < (u : ℝ) := by exact_mod_cast (by norm_num [u])
  have hw : 0 < (w : ℝ) := by exact_mod_cast (by norm_num [w])
  have hv : 0 < (v : ℝ) := by exact_mod_cast (by norm_num [v])
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (by norm_num [p, rho, t])
  have hmiddle : 0 < 1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
      (1 / (p : ℝ) - 1) + (w : ℝ) := by
    have hrecip : 0 ≤ 1 / (p : ℝ) - 1 := by
      rw [sub_nonneg]
      exact (le_div_iff₀ hp0).2 (by linarith)
    positivity
  have hQ : 0 < (1 + (u : ℝ)) ^ (n - y) *
      (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
      (1 + (v : ℝ)) ^ (2 * y) := by positivity
  have hx : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
  have hdecay : Real.log (p : ℝ) ≤ -(d : ℝ) := by
    have h := decay_lt_log
    exact le_of_lt (by linarith)
  rw [Real.log_mul (by positivity) hQ.ne', Real.log_pow]
  calc
    (x : ℝ) * Real.log (p : ℝ) + Real.log
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
        (1 + (v : ℝ)) ^ (2 * y))
        ≤ -(d : ℝ) * x + ((alpha : ℝ) * n + (bY : ℝ) * y) := by
          apply add_le_add
          · nlinarith [mul_le_mul_of_nonneg_left hdecay hx]
          · exact recordTail_log_prefactor_bound_exact n y hy
    _ = _ := by ring

/-- Exponentiating the exact log-tail estimate gives the multiplicative prefactor bound used
for probability estimates. -/
theorem recordTail_prefactor_decay_bound_exact (n y x : ℕ) (hy : y ≤ n) :
    (p : ℝ) ^ x *
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
        (1 + (v : ℝ)) ^ (2 * y)) ≤
      Real.exp (-(d : ℝ) * x + (alpha : ℝ) * n + (bY : ℝ) * y) := by
  have hpos : 0 < (p : ℝ) ^ x *
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
        (1 + (v : ℝ)) ^ (2 * y)) := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (by norm_num [p, rho, t])
    have hu : 0 < (u : ℝ) := by exact_mod_cast (by norm_num [u])
    have hv : 0 < (v : ℝ) := by exact_mod_cast (by norm_num [v])
    have hw : 0 < (w : ℝ) := by exact_mod_cast (by norm_num [w])
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (by norm_num [p, rho, t])
    have hb : 0 < 1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
        (1 / (p : ℝ) - 1) + (w : ℝ) := by
      have hrecip : 0 ≤ 1 / (p : ℝ) - 1 := by
        rw [sub_nonneg]
        exact (le_div_iff₀ hp0).2 (by linarith)
      positivity
    positivity
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (recordTail_log_decay_bound_exact n y x hy)

/-- Real-exponent version matching the tail parameter in the filtered seed-event theorem. -/
theorem recordTail_log_decay_bound_real_exact (n y : ℕ) (x : ℝ) (hy : y ≤ n)
    (hx : 0 ≤ x) :
    Real.log ((p : ℝ) ^ x *
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
        (1 + (v : ℝ)) ^ (2 * y)) ) ≤
      -(d : ℝ) * x + (alpha : ℝ) * n + (bY : ℝ) * y := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (by norm_num [p, rho, t])
  have hu : 0 < (u : ℝ) := by exact_mod_cast (by norm_num [u])
  have hw : 0 < (w : ℝ) := by exact_mod_cast (by norm_num [w])
  have hv : 0 < (v : ℝ) := by exact_mod_cast (by norm_num [v])
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (by norm_num [p, rho, t])
  have hrecip : 0 ≤ 1 / (p : ℝ) - 1 := by
    rw [sub_nonneg]
    exact (le_div_iff₀ hp0).2 (by linarith)
  have hQ : 0 < (1 + (u : ℝ)) ^ (n - y) *
      (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
        (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y * (1 + (v : ℝ)) ^ (2 * y) := by positivity
  have hdecay : Real.log (p : ℝ) ≤ -(d : ℝ) := by
    have h := decay_lt_log
    exact le_of_lt (by linarith)
  rw [Real.log_mul (Real.rpow_pos_of_pos hp0 x).ne' hQ.ne', Real.log_rpow hp0 x]
  calc
    x * Real.log (p : ℝ) + Real.log
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
          (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y * (1 + (v : ℝ)) ^ (2 * y))
        ≤ -(d : ℝ) * x + ((alpha : ℝ) * n + (bY : ℝ) * y) := by
          apply add_le_add
          · nlinarith [mul_le_mul_of_nonneg_left hdecay hx]
          · exact recordTail_log_prefactor_bound_exact n y hy
    _ = _ := by ring

/-- The real-exponent tail product is bounded by the corresponding exponential. -/
theorem recordTail_prefactor_decay_bound_real_exact (n y : ℕ) (x : ℝ) (hy : y ≤ n)
    (hx : 0 ≤ x) :
    (p : ℝ) ^ x *
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
        (1 + (v : ℝ)) ^ (2 * y)) ≤
      Real.exp (-(d : ℝ) * x + (alpha : ℝ) * n + (bY : ℝ) * y) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (by norm_num [p, rho, t])
  have hu : 0 < (u : ℝ) := by exact_mod_cast (by norm_num [u])
  have hw : 0 < (w : ℝ) := by exact_mod_cast (by norm_num [w])
  have hv : 0 < (v : ℝ) := by exact_mod_cast (by norm_num [v])
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (by norm_num [p, rho, t])
  have hrecip : 0 ≤ 1 / (p : ℝ) - 1 := by
    rw [sub_nonneg]
    exact (le_div_iff₀ hp0).2 (by linarith)
  have hQ : 0 < (1 + (u : ℝ)) ^ (n - y) *
      (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
        (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y * (1 + (v : ℝ)) ^ (2 * y) := by positivity
  have hpos : 0 < (p : ℝ) ^ x *
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
        (1 + (v : ℝ)) ^ (2 * y)) := mul_pos (Real.rpow_pos_of_pos hp0 x) hQ
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (recordTail_log_decay_bound_real_exact n y x hy hx)

/-- Any event probability controlled by the focal-set seed-tail prefactor has explicit
exponential decay in its real excess threshold. -/
theorem recordTail_probability_exp_bound_real_exact {n y : ℕ} (x q : ℝ)
    (hy : y ≤ n) (hx : 0 ≤ x)
    (hq : q ≤ (p : ℝ) ^ x *
      ((1 + (u : ℝ)) ^ (n - y) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) + (w : ℝ)) ^ y *
        (1 + (v : ℝ)) ^ (2 * y))) :
    q ≤ Real.exp (-(d : ℝ) * x + (alpha : ℝ) * n + (bY : ℝ) * y) :=
  hq.trans (recordTail_prefactor_decay_bound_real_exact n y x hy hx)

/-- The exact rational tilt certificate supplies the generator and witness weights in the
finite role-assignment product: activation and active generators are separate choices, and each
pays the overlap correction on labels in `Y`. This proves the analytic generating-factor bound;
it does not yet connect an adaptive residual family to the fixed-role events. -/
theorem certified_recordRoleChoice_tail_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) :
    (∑ f : ι → Fin 4, ∏ e,
      recordRoleChoiceWeight Y
        ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
        (3 * (rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
        (p : ℝ)
        ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) ≤
      (1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
  have hp1 : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
  have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
  have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
  have h1p : 0 ≤ 1 - (p : ℝ) := by linarith
  apply recordRoleChoice_tail_generating_function Y
    ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
    (3 * (rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
    (p : ℝ)
    ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ))
    (u : ℝ) (w : ℝ)
  · positivity
  · positivity
  · exact hp
  · positivity
  · exact witness_tilt.le
  · calc
      _ = (rho : ℝ) * ((p : ℝ) ^ ((mu : ℝ) - 1 / 4) +
            3 * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) := by ring
      _ ≤ (u : ℝ) := generator_tilt.le

/-- Combining the certified disjoint role generating product with the tilted affine-pattern
count gives the complete finite combinatorial factor in the residual-tail union bound. -/
theorem certified_recordRoleChoice_affine_tail_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (d : ℕ) :
    (∑ f : ι → Fin 4, ∏ e,
      recordRoleChoiceWeight Y
        ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
        (3 * (rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
        (p : ℝ)
        ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) *
      ((v : ℝ) ^ d *
        (∑ i ∈ Finset.range (min d (2 * Y.card) + 1),
          ((2 * Y.card).choose i : ℝ))) ≤
      (1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card *
        (1 + (v : ℝ)) ^ (2 * Y.card) := by
  have hrole := certified_recordRoleChoice_tail_bound Y
  have hpattern := weighted_binomial_partial_sum_le
    (m := 2 * Y.card) (d := d) (v := (v : ℝ))
    (by exact_mod_cast (show 0 ≤ v by decide +kernel))
    (by exact_mod_cast (show v ≤ 1 by decide +kernel))
  have hrole0 : 0 ≤
      (∑ f : ι → Fin 4, ∏ e,
        recordRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          (3 * (rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
          (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
    apply Finset.sum_nonneg
    intro f hf
    apply Finset.prod_nonneg
    intro e he
    simp only [recordRoleChoiceWeight]
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
    have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
    have h1p : 0 ≤ 1 - (p : ℝ) := by
      have : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
      linarith
    split_ifs <;> positivity
  have hv0 : 0 ≤ (v : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)
  have hpattern0 : 0 ≤ (v : ℝ) ^ d *
      (∑ i ∈ Finset.range (min d (2 * Y.card) + 1),
        ((2 * Y.card).choose i : ℝ)) := by
    apply mul_nonneg
    · exact pow_nonneg (by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)) _
    · apply Finset.sum_nonneg
      intro i hi
      positivity
  have hupper0 : 0 ≤
      (1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card := by
    have hu : 0 ≤ (u : ℝ) := by exact_mod_cast (show 0 ≤ u by decide +kernel)
    have hw : 0 ≤ (w : ℝ) := by exact_mod_cast (show 0 ≤ w by decide +kernel)
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    positivity
  exact mul_le_mul hrole hpattern hpattern0 hupper0

/-- Apply the exact role tilt to assignment-dependent residual families cut out by two
shared-point affine tests. The RHS is the complete sign-pattern count times the certified
four-choice generating factor; this is the direct weighted bridge between those two analytic
components. -/
theorem certified_affine_role_residual_sum_bound
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (Y : Finset ι)
    (vfun : (ι → Fin 4) → Fin 2 × ι → X →ₗ[ℝ] ℝ)
    (cfun : (ι → Fin 4) → Fin 2 × ι → ℝ)
    (F : (ι → Fin 4) → Finset (Finset ι))
    (hF : ∀ f R, R ∈ F f → ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ R then 0 < vfun f (s, i) x + cfun f (s, i)
      else vfun f (s, i) x + cfun f (s, i) < 0) :
    (∑ f : ι → Fin 4, ∑ R ∈ F f,
      ∏ e, recordRoleChoiceWeight Y
        ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
        (3 * (rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
        (p : ℝ)
        ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) ≤
      (∑ k ∈ Finset.Iic (Module.finrank ℝ X), (2 * Fintype.card ι).choose k) *
        ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card) := by
  let W : (ι → Fin 4) → ℝ := fun f => ∏ e,
    recordRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      (3 * (rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hW : ∀ f, 0 ≤ W f := by
    intro f
    apply Finset.prod_nonneg
    intro e he
    simp only [recordRoleChoiceWeight]
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
    have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
    have h1p : 0 ≤ 1 - (p : ℝ) := by
      have h : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
      linarith
    split_ifs <;> positivity
  have hcount := affine_weighted_residual_family_bound vfun cfun F hF W hW
  have hrole := certified_recordRoleChoice_tail_bound Y
  have hN : 0 ≤
      (∑ k ∈ Finset.Iic (Module.finrank ℝ X), (2 * Fintype.card ι).choose k : ℝ) := by
    apply Finset.sum_nonneg
    intro k hk
    positivity
  calc
    _ ≤ (∑ k ∈ Finset.Iic (Module.finrank ℝ X),
          (2 * Fintype.card ι).choose k : ℝ) * (∑ f, W f) := by
        simpa [W] using hcount
    _ ≤ (∑ k ∈ Finset.Iic (Module.finrank ℝ X),
          (2 * Fintype.card ι).choose k : ℝ) *
          ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
            (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card) :=
        mul_le_mul_of_nonneg_left (by simpa [W] using hrole) hN
    _ = _ := by
      congr 1
      norm_cast

/-- The dimension-truncated affine count combines with the certified role tilt and the
binomial tilt into the exact global residual-family factor. This is the tail form of the
weighted bridge; its remaining hypothesis is the parametric dimension bound from the matroid
analysis. -/
theorem certified_affine_role_residual_tail_bound
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (Y : Finset ι) (d : ℕ) (hdim : Module.finrank ℝ X ≤ d)
    (vfun : (ι → Fin 4) → Fin 2 × ι → X →ₗ[ℝ] ℝ)
    (cfun : (ι → Fin 4) → Fin 2 × ι → ℝ)
    (F : (ι → Fin 4) → Finset (Finset ι))
    (hF : ∀ f R, R ∈ F f → ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ R then 0 < vfun f (s, i) x + cfun f (s, i)
      else vfun f (s, i) x + cfun f (s, i) < 0) :
    (v : ℝ) ^ d *
      (∑ f : ι → Fin 4, ∑ R ∈ F f,
        ∏ e, recordRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          (3 * (rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
          (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) ≤
      ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card) *
        (1 + (v : ℝ)) ^ (2 * Fintype.card ι) := by
  let W : (ι → Fin 4) → ℝ := fun f => ∏ e,
    recordRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      (3 * (rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hW : ∀ f, 0 ≤ W f := by
    intro f
    apply Finset.prod_nonneg
    intro e he
    simp only [recordRoleChoiceWeight]
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
    have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
    have h1p : 0 ≤ 1 - (p : ℝ) := by
      have h : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
      linarith
    split_ifs <;> positivity
  have hcount := affine_weighted_residual_family_bound_cutoff d hdim vfun cfun F hF W hW
  have hrole := certified_recordRoleChoice_tail_bound Y
  have hpattern := weighted_binomial_partial_sum_le
    (m := 2 * Fintype.card ι) (d := d) (v := (v : ℝ))
    (by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel))
    (by exact_mod_cast (show v ≤ 1 by decide +kernel))
  have hv0 : 0 ≤ (v : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)
  have hrole0 : 0 ≤
      (1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card := by
    have hu : 0 ≤ (u : ℝ) := by exact_mod_cast (show 0 ≤ u by decide +kernel)
    have hw : 0 ≤ (w : ℝ) := by exact_mod_cast (show 0 ≤ w by decide +kernel)
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    positivity
  have hS0 : 0 ≤
      (∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
        ((2 * Fintype.card ι).choose i : ℝ)) := by
    apply Finset.sum_nonneg
    intro i hi
    positivity
  calc
    _ ≤ (v : ℝ) ^ d *
        ((∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
          ((2 * Fintype.card ι).choose i : ℝ)) *
          ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
            (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hv0 d)
      calc
        _ ≤ (∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
              ((2 * Fintype.card ι).choose i : ℝ)) * (∑ f, W f) := by
          simpa [W] using hcount
        _ ≤ (∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
              ((2 * Fintype.card ι).choose i : ℝ)) *
              ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
                (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card) :=
          mul_le_mul_of_nonneg_left (by simpa [W] using hrole) hS0
    _ = ((v : ℝ) ^ d *
        (∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
          ((2 * Fintype.card ι).choose i : ℝ))) *
          ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
            (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card) := by ring
    _ ≤ (1 + (v : ℝ)) ^ (2 * Fintype.card ι) *
          ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
            (1 + (u : ℝ) / (p : ℝ) + (w : ℝ)) ^ Y.card) :=
      mul_le_mul_of_nonneg_right hpattern hrole0
    _ = _ := by ring

/-- Combine the refined six-role generating factor with the dimension-capped affine residual
count. This is the complete analytic tail inequality for a finite assignment-indexed affine
family, conditional only on its two-stream representation and dimension cap. -/
theorem certified_six_role_affine_residual_tail_bound
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (Y : Finset ι) (d : ℕ) (hdim : Module.finrank ℝ X ≤ d)
    (vfun : (ι → Fin 6) → Fin 2 × ι → X →ₗ[ℝ] ℝ)
    (cfun : (ι → Fin 6) → Fin 2 × ι → ℝ)
    (F : (ι → Fin 6) → Finset (Finset ι))
    (hF : ∀ f R, R ∈ F f → ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ R then 0 < vfun f (s, i) x + cfun f (s, i)
      else vfun f (s, i) x + cfun f (s, i) < 0) :
    (v : ℝ) ^ d *
      (∑ f : ι → Fin 6, ∑ R ∈ F f,
        ∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
          (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) ≤
      ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
          (w : ℝ)) ^ Y.card) * (1 + (v : ℝ)) ^ (2 * Fintype.card ι) := by
  let W : (ι → Fin 6) → ℝ := fun f => ∏ e,
    recordSixRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hW : ∀ f, 0 ≤ W f := by
    intro f
    apply Finset.prod_nonneg
    intro e he
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by decide +kernel)
    have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    simp only [recordSixRoleChoiceWeight]
    split_ifs <;> positivity
  have hcount := affine_weighted_residual_family_bound_cutoff d hdim vfun cfun F hF W hW
  have hpR : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
  have hpR1 : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by decide +kernel)
  have hrhoR : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
  have hvR : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
  have hrole := recordSixRoleChoice_tail_generating_function Y
    ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
    ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
    (p : ℝ)
    ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ))
    (u : ℝ) (w : ℝ)
    (mul_nonneg hrhoR.le (Real.rpow_nonneg hpR.le _))
    (div_nonneg (mul_nonneg hrhoR.le (Real.rpow_nonneg hpR.le _)) hvR.le)
    hpR hpR1
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hpR1) (Real.rpow_nonneg hpR.le _)) hvR.le)
    witness_tilt.le
    (by calc
      _ = (rho : ℝ) * ((p : ℝ) ^ ((mu : ℝ) - 1 / 4) +
            3 * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) := by ring
      _ ≤ (u : ℝ) := generator_tilt.le)
  have hpattern := weighted_binomial_partial_sum_le
    (m := 2 * Fintype.card ι) (d := d) (v := (v : ℝ))
    (by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel))
    (by exact_mod_cast (show v ≤ 1 by decide +kernel))
  have hv0 : 0 ≤ (v : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)
  have hbase0 : 0 ≤
      (1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
          (w : ℝ)) ^ Y.card := by
    have hu : 0 ≤ (u : ℝ) := by exact_mod_cast (show 0 ≤ u by decide +kernel)
    have hw : 0 ≤ (w : ℝ) := by exact_mod_cast (show 0 ≤ w by decide +kernel)
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by decide +kernel)
    have hr : 0 ≤ 1 / (p : ℝ) - 1 := by
      apply sub_nonneg.mpr
      exact (le_div_iff₀ hp).2 (by nlinarith)
    positivity
  have hS0 : 0 ≤
      (∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
        ((2 * Fintype.card ι).choose i : ℝ)) := by
    apply Finset.sum_nonneg
    intro i hi
    positivity
  calc
    _ ≤ (v : ℝ) ^ d *
        ((∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
          ((2 * Fintype.card ι).choose i : ℝ)) *
          ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
            (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
              (w : ℝ)) ^ Y.card)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hv0 d)
      calc
        _ ≤ (∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
              ((2 * Fintype.card ι).choose i : ℝ)) * (∑ f, W f) := by
          simpa [W] using hcount
        _ ≤ (∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
              ((2 * Fintype.card ι).choose i : ℝ)) *
              ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
                (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
                  (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) :=
          mul_le_mul_of_nonneg_left (by simpa [W] using hrole) hS0
    _ = ((v : ℝ) ^ d *
        (∑ i ∈ Finset.range (min d (2 * Fintype.card ι) + 1),
          ((2 * Fintype.card ι).choose i : ℝ))) *
          ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
            (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
              (w : ℝ)) ^ Y.card) := by ring
    _ ≤ (1 + (v : ℝ)) ^ (2 * Fintype.card ι) *
          ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
            (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
              (w : ℝ)) ^ Y.card) :=
      mul_le_mul_of_nonneg_right hpattern hbase0
    _ = _ := by ring

/-- Exact six-role tilt bound matching the refined record expression. The three active
subroles have per-label weight `rho * p^mu / v`; only two pay the overlap correction on tested
labels, while activation generators do not overlap residuals. -/
theorem certified_recordSixRoleChoice_tail_bound {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Y : Finset ι) :
    (∑ f : ι → Fin 6, ∏ e, recordSixRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) ≤
      (1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
          (w : ℝ)) ^ Y.card := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by decide +kernel)
  have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
  have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
  apply recordSixRoleChoice_tail_generating_function Y
    ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
    ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
    (p : ℝ)
    ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ))
    (u : ℝ) (w : ℝ)
  · exact mul_nonneg hrho.le (Real.rpow_nonneg hp.le _)
  · exact div_nonneg (mul_nonneg hrho.le (Real.rpow_nonneg hp.le _)) hv.le
  · exact hp
  · exact hp1
  · exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg hp.le _)) hv.le
  · exact witness_tilt.le
  · calc
      _ = (rho : ℝ) * ((p : ℝ) ^ ((mu : ℝ) - 1 / 4) +
            3 * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) := by ring
      _ ≤ (u : ℝ) := generator_tilt.le

/-- Refined assignment-dependent affine tail bound. Here the affine dimension may vary with
the six-role assignment and is capped by the number of active-generator and witness labels; its
`v`-power is paired assignment-by-assignment with the `1/v` tilts. -/
theorem certified_six_role_varying_affine_tail_bound
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (Y : Finset ι)
    (vfun : (ι → Fin 6) → Fin 2 × ι → X →ₗ[ℝ] ℝ)
    (cfun : (ι → Fin 6) → Fin 2 × ι → ℝ)
    (F : (ι → Fin 6) → Finset (Finset ι))
    (hF : ∀ f R, R ∈ F f → ∃ x, ∀ s : Fin 2, ∀ i : ι,
      if i ∈ R then 0 < vfun f (s, i) x + cfun f (s, i)
      else vfun f (s, i) x + cfun f (s, i) < 0)
    (hdim : ∀ f : ι → Fin 6, Module.finrank ℝ X ≤
      (recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 4 ∪ recordSixRoleAssignmentClass f 5).card) :
    (∑ f : ι → Fin 6,
      (v : ℝ) ^ (recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 4 ∪ recordSixRoleAssignmentClass f 5).card *
        (∑ R ∈ F f,
          ∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
            (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) ≤
      ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
          (w : ℝ)) ^ Y.card) * (1 + (v : ℝ)) ^ (2 * Fintype.card ι) := by
  let d : (ι → Fin 6) → ℕ := fun f =>
    (recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
      recordSixRoleAssignmentClass f 4 ∪ recordSixRoleAssignmentClass f 5).card
  let W : (ι → Fin 6) → ℝ := fun f => ∏ e,
    recordSixRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hW : ∀ f, 0 ≤ W f := by
    intro f
    apply Finset.prod_nonneg
    intro e he
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by decide +kernel)
    have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    simp only [recordSixRoleChoiceWeight]
    split_ifs <;> positivity
  have hv0 : 0 ≤ (v : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)
  have hv1 : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by decide +kernel)
  have hcount := affine_weighted_residual_family_bound_varying_cutoff
    d (by intro f; exact hdim f) vfun cfun F hF W hW (v : ℝ) hv0 hv1
  have hrole := certified_recordSixRoleChoice_tail_bound Y
  have hfactor : 0 ≤ (1 + (v : ℝ)) ^ (2 * Fintype.card ι) := by positivity
  calc
    _ ≤ (1 + (v : ℝ)) ^ (2 * Fintype.card ι) * (∑ f, W f) := by
      simpa [W, d] using hcount
    _ ≤ (1 + (v : ℝ)) ^ (2 * Fintype.card ι) *
        ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) :=
      mul_le_mul_of_nonneg_left (by simpa [W] using hrole) hfactor
    _ = _ := by ring

/-- Concrete six-role affine tail theorem with assignment-dependent coordinate spaces. For each
role assignment the affine variables are explicitly `Fin (j₁+z) → ℝ`, represented by the number
of active-generator plus witness labels. It combines the variable-dimensional sign-pattern count
with the exact certified role tilt. -/
theorem certified_six_role_fin_affine_tail_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Finset ι)
    (vfun : ∀ f : ι → Fin 6, Fin 2 × ι →
      (Fin (recordSixRoleResidualDimension f) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ f : ι → Fin 6, Fin 2 × ι → ℝ)
    (F : (ι → Fin 6) → Finset (Finset ι))
    (hF : ∀ f R, R ∈ F f →
      ∃ x : Fin (recordSixRoleResidualDimension f) → ℝ, ∀ s : Fin 2, ∀ i : ι,
        if i ∈ R then 0 < vfun f (s, i) x + cfun f (s, i)
        else vfun f (s, i) x + cfun f (s, i) < 0) :
    (∑ f : ι → Fin 6,
      (v : ℝ) ^ recordSixRoleResidualDimension f *
        (∑ R ∈ F f,
          ∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
            (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) ≤
      ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
          (w : ℝ)) ^ Y.card) * (1 + (v : ℝ)) ^ (2 * Fintype.card ι) := by
  let W : (ι → Fin 6) → ℝ := fun f => ∏ e,
    recordSixRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hW : ∀ f, 0 ≤ W f := by
    intro f
    apply Finset.prod_nonneg
    intro e he
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by decide +kernel)
    have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    simp only [recordSixRoleChoiceWeight]
    split_ifs <;> positivity
  have hv0 : 0 ≤ (v : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)
  have hv1 : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by decide +kernel)
  have hcount := affine_weighted_residual_family_bound_fin
    recordSixRoleResidualDimension vfun cfun F hF W hW (v : ℝ) hv0 hv1
  have hrole := certified_recordSixRoleChoice_tail_bound Y
  have hfactor : 0 ≤ (1 + (v : ℝ)) ^ (2 * Fintype.card ι) := by positivity
  calc
    _ ≤ (1 + (v : ℝ)) ^ (2 * Fintype.card ι) * (∑ f, W f) := by
      simpa [W] using hcount
    _ ≤ (1 + (v : ℝ)) ^ (2 * Fintype.card ι) *
        ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) :=
      mul_le_mul_of_nonneg_left (by simpa [W] using hrole) hfactor
    _ = _ := by ring

/-- Six-role weighted tail bound using intersection residuals: only the both-positive condition
is required for membership, so mixed stream signs are allowed outside the residual. -/
theorem certified_six_role_fin_affine_intersection_tail_bound_on
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Finset ι)
    (vfun : ∀ f : ι → Fin 6, Fin 2 × ι →
      (Fin (recordSixRoleResidualDimension f) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ f : ι → Fin 6, Fin 2 × ι → ℝ)
    (F : (ι → Fin 6) → Finset (Finset ι))
    (hRY : ∀ f R, R ∈ F f → R ⊆ Y)
    (hF : ∀ f R, R ∈ F f →
      ∃ x : Fin (recordSixRoleResidualDimension f) → ℝ,
        (∀ s i, vfun f (s, i) x + cfun f (s, i) ≠ 0) ∧
        ∀ i, i ∈ R ↔
          (0 < vfun f (0, i) x + cfun f (0, i) ∧
           0 < vfun f (1, i) x + cfun f (1, i))) :
    (∑ f : ι → Fin 6,
      (v : ℝ) ^ recordSixRoleResidualDimension f *
        (∑ R ∈ F f,
          ∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
            (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) ≤
      ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
          (w : ℝ)) ^ Y.card) * (1 + (v : ℝ)) ^ (2 * Y.card) := by
  let W : (ι → Fin 6) → ℝ := fun f => ∏ e,
    recordSixRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      (p : ℝ) ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hW : ∀ f, 0 ≤ W f := by
    intro f
    apply Finset.prod_nonneg
    intro e he
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by decide +kernel)
    have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    simp only [recordSixRoleChoiceWeight]
    split_ifs <;> positivity
  have hv0 : 0 ≤ (v : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)
  have hv1 : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by decide +kernel)
  have hcount := affine_weighted_intersection_residual_family_bound_fin_on Y
    recordSixRoleResidualDimension vfun cfun F hRY hF W hW (v : ℝ) hv0 hv1
  have hrole := certified_recordSixRoleChoice_tail_bound Y
  have hfactor : 0 ≤ (1 + (v : ℝ)) ^ (2 * Y.card) := by positivity
  calc
    _ ≤ (1 + (v : ℝ)) ^ (2 * Y.card) * (∑ f, W f) := by simpa [W] using hcount
    _ ≤ (1 + (v : ℝ)) ^ (2 * Y.card) *
        ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) :=
      mul_le_mul_of_nonneg_left (by simpa [W] using hrole) hfactor
    _ = _ := by ring

/-- Focal-set refinement of the six-role affine tail bound. If every residual lies in `Y`,
the affine sign-pattern and geometric factors count only the two pivot tests per focal label. -/
theorem certified_six_role_fin_affine_tail_bound_on
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Finset ι)
    (vfun : ∀ f : ι → Fin 6, Fin 2 × ι →
      (Fin (recordSixRoleResidualDimension f) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ f : ι → Fin 6, Fin 2 × ι → ℝ)
    (F : (ι → Fin 6) → Finset (Finset ι))
    (hRY : ∀ f R, R ∈ F f → R ⊆ Y)
    (hF : ∀ f R, R ∈ F f →
      ∃ x : Fin (recordSixRoleResidualDimension f) → ℝ, ∀ s : Fin 2, ∀ i : ι,
        if i ∈ R then 0 < vfun f (s, i) x + cfun f (s, i)
        else vfun f (s, i) x + cfun f (s, i) < 0) :
    (∑ f : ι → Fin 6,
      (v : ℝ) ^ recordSixRoleResidualDimension f *
        (∑ R ∈ F f,
          ∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
            (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) ≤
      ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
          (w : ℝ)) ^ Y.card) * (1 + (v : ℝ)) ^ (2 * Y.card) := by
  let W : (ι → Fin 6) → ℝ := fun f => ∏ e,
    recordSixRoleChoiceWeight Y
      ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hW : ∀ f, 0 ≤ W f := by
    intro f
    apply Finset.prod_nonneg
    intro e he
    have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by decide +kernel)
    have hrho : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    simp only [recordSixRoleChoiceWeight]
    split_ifs <;> positivity
  have hv0 : 0 ≤ (v : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ v by decide +kernel)
  have hv1 : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by decide +kernel)
  have hcount := affine_weighted_residual_family_bound_fin_on Y
    recordSixRoleResidualDimension vfun cfun F hRY hF W hW (v : ℝ) hv0 hv1
  have hrole := certified_recordSixRoleChoice_tail_bound Y
  have hfactor : 0 ≤ (1 + (v : ℝ)) ^ (2 * Y.card) := by positivity
  calc
    _ ≤ (1 + (v : ℝ)) ^ (2 * Y.card) * (∑ f, W f) := by simpa [W] using hcount
    _ ≤ (1 + (v : ℝ)) ^ (2 * Y.card) *
        ((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) :=
      mul_le_mul_of_nonneg_left (by simpa [W] using hrole) hfactor
    _ = _ := by ring

/-- Filtering an assignment-indexed affine family to witnesses with residual excess above
`x` preserves the full affine counting bound. The explicit `p^x` factor is kept for the final
exponential tail estimate; no extra geometric assumptions are introduced by the filter. -/
theorem certified_six_role_fin_affine_tail_bound_filter_excess
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Finset ι)
    (vfun : ∀ f : ι → Fin 6, Fin 2 × ι →
      (Fin (recordSixRoleResidualDimension f) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ f : ι → Fin 6, Fin 2 × ι → ℝ)
    (F : (ι → Fin 6) → Finset (Finset ι)) (x : ℝ) (hx : 0 ≤ x)
    (hRY : ∀ f R, R ∈ F f → R ⊆ Y)
    (hF : ∀ f R, R ∈ F f →
      ∃ y : Fin (recordSixRoleResidualDimension f) → ℝ, ∀ s : Fin 2, ∀ i : ι,
        if i ∈ R then 0 < vfun f (s, i) y + cfun f (s, i)
        else vfun f (s, i) y + cfun f (s, i) < 0) :
    (p : ℝ) ^ x *
      (∑ f : ι → Fin 6, (v : ℝ) ^ recordSixRoleResidualDimension f *
        (∑ R ∈ (F f).filter (fun R => x < (R.card : ℝ) -
          ((mu : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass f 1).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
          (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card),
          ∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) ≤
      (p : ℝ) ^ x *
        (((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) *
          (1 + (v : ℝ)) ^ (2 * Y.card)) := by
  classical
  let F' : (ι → Fin 6) → Finset (Finset ι) := fun f =>
    (F f).filter (fun R => x < (R.card : ℝ) -
      ((mu : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
  have hRY' : ∀ f R, R ∈ F' f → R ⊆ Y := by
    intro f R hR
    exact hRY f R (Finset.mem_filter.mp hR).1
  have hF' : ∀ f R, R ∈ F' f →
      ∃ y : Fin (recordSixRoleResidualDimension f) → ℝ, ∀ s : Fin 2, ∀ i : ι,
        if i ∈ R then 0 < vfun f (s, i) y + cfun f (s, i)
        else vfun f (s, i) y + cfun f (s, i) < 0 := by
    intro f R hR
    exact hF f R (Finset.mem_filter.mp hR).1
  have hbound := certified_six_role_fin_affine_tail_bound_on Y vfun cfun F' hRY' hF'
  have hpx : 0 ≤ (p : ℝ) ^ x := by
    apply Real.rpow_nonneg
    exact_mod_cast (show (0 : ℚ) ≤ p by decide +kernel)
  calc
    _ ≤ (p : ℝ) ^ x *
        (((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) *
          (1 + (v : ℝ)) ^ (2 * Y.card)) :=
      mul_le_mul_of_nonneg_left (by simpa [F'] using hbound) hpx
    _ = _ := rfl

/-- Threshold-filtered focal-set tail bound for the correct two-stream intersection residual.
The affine witness only needs to realize membership as simultaneous positivity; outside the
intersection one stream may still be positive. -/
theorem certified_six_role_fin_affine_intersection_tail_bound_filter_excess
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Finset ι)
    (vfun : ∀ f : ι → Fin 6, Fin 2 × ι →
      (Fin (recordSixRoleResidualDimension f) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ f : ι → Fin 6, Fin 2 × ι → ℝ)
    (F : (ι → Fin 6) → Finset (Finset ι)) (x : ℝ) (hx : 0 ≤ x)
    (hRY : ∀ f R, R ∈ F f →
      x < (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass f 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card → R ⊆ Y)
    (hF : ∀ f R, R ∈ F f →
      x < (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass f 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card →
      ∃ y : Fin (recordSixRoleResidualDimension f) → ℝ,
        (∀ s i, vfun f (s, i) y + cfun f (s, i) ≠ 0) ∧
        ∀ i, i ∈ R ↔
          (0 < vfun f (0, i) y + cfun f (0, i) ∧
           0 < vfun f (1, i) y + cfun f (1, i))) :
    (p : ℝ) ^ x *
      (∑ f : ι → Fin 6, (v : ℝ) ^ recordSixRoleResidualDimension f *
        (∑ R ∈ (F f).filter (fun R => x < (R.card : ℝ) -
          ((mu : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass f 1).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
          (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card),
          ∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4)
            ) ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e))) ≤
      (p : ℝ) ^ x *
        (((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) *
          (1 + (v : ℝ)) ^ (2 * Y.card)) := by
  classical
  let F' : (ι → Fin 6) → Finset (Finset ι) := fun f =>
    (F f).filter (fun R => x < (R.card : ℝ) -
      ((mu : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
  have hRY' : ∀ f R, R ∈ F' f → R ⊆ Y := by
    intro f R hR
    have hR' := Finset.mem_filter.mp hR
    exact hRY f R hR'.1 (by simpa [F'] using hR'.2)
  have hF' : ∀ f R, R ∈ F' f →
      ∃ y : Fin (recordSixRoleResidualDimension f) → ℝ,
        (∀ s i, vfun f (s, i) y + cfun f (s, i) ≠ 0) ∧
        ∀ i, i ∈ R ↔
          (0 < vfun f (0, i) y + cfun f (0, i) ∧
           0 < vfun f (1, i) y + cfun f (1, i)) := by
    intro f R hR
    have hR' := Finset.mem_filter.mp hR
    exact hF f R hR'.1 (by simpa [F'] using hR'.2)
  have hbound := certified_six_role_fin_affine_intersection_tail_bound_on
    Y vfun cfun F' hRY' hF'
  have hpx : 0 ≤ (p : ℝ) ^ x := by
    apply Real.rpow_nonneg
    exact_mod_cast (show (0 : ℚ) ≤ p by decide +kernel)
  calc
    _ ≤ (p : ℝ) ^ x *
        (((1 + (u : ℝ)) ^ (Fintype.card ι - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) *
          (1 + (v : ℝ)) ^ (2 * Y.card)) :=
      mul_le_mul_of_nonneg_left (by simpa [F'] using hbound) hpx
    _ = _ := rfl

/-- The real-valued residual exponent is nonnegative whenever the corresponding integer
rank/cardinality accounting establishes the exact weighted budget used by the source tilt.
The coefficients are the shipped rationals: `8(μ-1/4)=81`, `8μ=83`, and `8ν=84`.
This isolates the purely arithmetic conversion from the still-open matroid resource estimate. -/
theorem recordSixRole_classes_slack_of_integer_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) (f : ι → Fin 6)
    (hbound : 81 * (recordSixRoleAssignmentClass f 1).card +
      83 * (recordSixRoleAssignmentClass f 2).card +
      83 * (recordSixRoleAssignmentClass f 3).card +
      83 * (recordSixRoleAssignmentClass f 4).card +
      84 * (recordSixRoleAssignmentClass f 5).card ≤ 8 * R.card) :
    0 ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card := by
  have hcast : (81 : ℝ) * (recordSixRoleAssignmentClass f 1).card +
      83 * (recordSixRoleAssignmentClass f 2).card +
      83 * (recordSixRoleAssignmentClass f 3).card +
      83 * (recordSixRoleAssignmentClass f 4).card +
      84 * (recordSixRoleAssignmentClass f 5).card ≤ 8 * (R.card : ℝ) := by
    exact_mod_cast hbound
  norm_num [mu, nu] at hcast ⊢
  linarith

/-- A positive residual-tail witness automatically satisfies the nonnegative slack premise
used by the role tilt: if its excess above all role charges exceeds a nonnegative threshold,
then its exponent slack is nonnegative. This is the event-local form of the slack condition
needed when applying the finite-family bound to a tail level. -/
theorem recordSixRole_classes_slack_of_excess
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) (f : ι → Fin 6) (x : ℝ) (hx : 0 ≤ x)
    (hexcess : x < (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card) :
    0 ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card := by
  linarith

/-- Exact exponential bookkeeping for a six-role probability summand. The probability-side
rates are `ρ` on all four generator roles, `1-p` on witnesses, and `p` on residual labels,
with the tested-overlap denominator split across the retained/omitted roles. Factoring out the
six-role tilt leaves only the residual-size slack exponent and one `v` per active/witness label.
The hypothesis-free identity is the algebraic interface; matroid geometry must still establish
that the residual-size slack is nonnegative and that the active/witness count meets the cutoff. -/
theorem recordSixRole_probability_tilt_factorization
    (rho p v alpha mu nu : ℝ) (g₀ g₂ g₃ g₄ z r o₂ o₄ : ℕ)
    (hrho : 0 < rho) (hp : 0 < p) (hp1 : p < 1) (hv : 0 < v) :
    rho ^ ((g₀ + g₂ + g₃ + g₄ : ℕ) : ℝ) * (1-p) ^ (z : ℝ) * p ^ (r : ℝ) /
        p ^ ((o₂ + o₄ : ℕ) : ℝ) =
      v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) *
        (rho * p ^ alpha) ^ (g₀ : ℝ) *
        ((rho * p ^ mu / v) ^ (g₂ : ℝ) / p ^ (o₂ : ℝ)) *
        (rho * p ^ mu / v) ^ (g₃ : ℝ) *
        ((rho * p ^ mu / v) ^ (g₄ : ℝ) / p ^ (o₄ : ℝ)) *
        ((1-p) * p ^ nu / v) ^ (z : ℝ) *
        p ^ ((r : ℝ) - alpha * g₀ - mu * g₂ - mu * g₃ - mu * g₄ - nu * z) := by
  have h1p : 0 < 1-p := by linarith
  have hvn : v ≠ 0 := ne_of_gt hv
  have hpn : p ≠ 0 := ne_of_gt hp
  have hpr : ∀ x : ℝ, 0 ≤ p ^ x := fun x => Real.rpow_nonneg hp.le x
  push_cast
  rw [Real.rpow_add hrho, Real.rpow_add hrho, Real.rpow_add hrho]
  rw [Real.rpow_add hp]
  rw [Real.rpow_add hv, Real.rpow_add hv, Real.rpow_add hv]
  rw [Real.div_rpow (by positivity) hv.le,
      Real.div_rpow (by positivity) hv.le,
      Real.div_rpow (by positivity) hv.le,
      Real.div_rpow (by positivity) hv.le]
  rw [Real.mul_rpow hrho.le (hpr alpha),
      Real.mul_rpow hrho.le (hpr mu), Real.mul_rpow hrho.le (hpr mu),
      Real.mul_rpow hrho.le (hpr mu), Real.mul_rpow h1p.le (hpr nu)]
  rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,
      ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  rw [Real.rpow_sub hp]
  field_simp [hpn, hvn]
  rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
  congr 1
  ring

/-- When residual labels dominate the six-role tilts and the variable dimension clears a
cutoff, the exact factorization is a termwise tail bound. This is the local bridge used by the
finite affine-family estimate; the actual matroid argument still has to prove both hypotheses
for the role assignment it produces. -/
theorem recordSixRole_probability_tilt_tail_bound
    (rho p v alpha mu nu cutoff : ℝ) (g₀ g₂ g₃ g₄ z r o₂ o₄ : ℕ)
    (hrho : 0 < rho) (hp : 0 < p) (hp1 : p < 1)
    (hv : 0 < v) (hv1 : v ≤ 1)
    (hSlack : 0 ≤ (r : ℝ) - alpha * g₀ - mu * g₂ - mu * g₃ - mu * g₄ - nu * z)
    (hCutoff : cutoff ≤ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ)) :
    rho ^ ((g₀ + g₂ + g₃ + g₄ : ℕ) : ℝ) * (1-p) ^ (z : ℝ) * p ^ (r : ℝ) /
        p ^ ((o₂ + o₄ : ℕ) : ℝ) ≤
      v ^ cutoff *
        ((rho * p ^ alpha) ^ (g₀ : ℝ) *
          ((rho * p ^ mu / v) ^ (g₂ : ℝ) / p ^ (o₂ : ℝ)) *
          (rho * p ^ mu / v) ^ (g₃ : ℝ) *
          ((rho * p ^ mu / v) ^ (g₄ : ℝ) / p ^ (o₄ : ℝ)) *
          ((1-p) * p ^ nu / v) ^ (z : ℝ)) := by
  have hid := recordSixRole_probability_tilt_factorization
    rho p v alpha mu nu g₀ g₂ g₃ g₄ z r o₂ o₄ hrho hp hp1 hv
  let T :=
    (rho * p ^ alpha) ^ (g₀ : ℝ) *
      ((rho * p ^ mu / v) ^ (g₂ : ℝ) / p ^ (o₂ : ℝ)) *
      (rho * p ^ mu / v) ^ (g₃ : ℝ) *
      ((rho * p ^ mu / v) ^ (g₄ : ℝ) / p ^ (o₄ : ℝ)) *
      ((1-p) * p ^ nu / v) ^ (z : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  rw [hid]
  have hpSlack : p ^ ((r : ℝ) - alpha * g₀ - mu * g₂ - mu * g₃ - mu * g₄ - nu * z) ≤ 1 :=
    Real.rpow_le_one hp.le hp1.le hSlack
  have hvDim : v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) ≤ v ^ cutoff :=
    Real.rpow_le_rpow_of_exponent_ge hv hv1 hCutoff
  calc
    _ = v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T *
        p ^ ((r : ℝ) - alpha * g₀ - mu * g₂ - mu * g₃ - mu * g₄ - nu * z) := by
      dsimp [T]
      ring
    _ ≤ v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T := by
      have hbase : 0 ≤ v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T :=
        mul_nonneg (Real.rpow_nonneg hv.le _) hT
      calc
        _ ≤ (v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T) * 1 :=
          mul_le_mul_of_nonneg_left hpSlack hbase
        _ = _ := by ring
    _ ≤ v ^ cutoff * T := mul_le_mul_of_nonneg_right hvDim hT

/-- Refined tail form of the six-role tilt: when residual excess is at least `x`, retain the
factor `p^x` from the residual exponent rather than discarding it with the slack bound by one. -/
theorem recordSixRole_probability_tilt_excess_bound
    (rho p v alpha mu nu cutoff x : ℝ) (g₀ g₂ g₃ g₄ z r o₂ o₄ : ℕ)
    (hrho : 0 < rho) (hp : 0 < p) (hp1 : p < 1)
    (hv : 0 < v) (hv1 : v ≤ 1) (hx : 0 ≤ x)
    (hExcess : x ≤ (r : ℝ) - alpha * g₀ - mu * g₂ - mu * g₃ - mu * g₄ - nu * z)
    (hCutoff : cutoff ≤ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ)) :
    rho ^ ((g₀ + g₂ + g₃ + g₄ : ℕ) : ℝ) * (1-p) ^ (z : ℝ) * p ^ (r : ℝ) /
        p ^ ((o₂ + o₄ : ℕ) : ℝ) ≤
      p ^ x * v ^ cutoff *
        ((rho * p ^ alpha) ^ (g₀ : ℝ) *
          ((rho * p ^ mu / v) ^ (g₂ : ℝ) / p ^ (o₂ : ℝ)) *
          (rho * p ^ mu / v) ^ (g₃ : ℝ) *
          ((rho * p ^ mu / v) ^ (g₄ : ℝ) / p ^ (o₄ : ℝ)) *
          ((1-p) * p ^ nu / v) ^ (z : ℝ)) := by
  have hid := recordSixRole_probability_tilt_factorization
    rho p v alpha mu nu g₀ g₂ g₃ g₄ z r o₂ o₄ hrho hp hp1 hv
  let T :=
    (rho * p ^ alpha) ^ (g₀ : ℝ) *
      ((rho * p ^ mu / v) ^ (g₂ : ℝ) / p ^ (o₂ : ℝ)) *
      (rho * p ^ mu / v) ^ (g₃ : ℝ) *
      ((rho * p ^ mu / v) ^ (g₄ : ℝ) / p ^ (o₄ : ℝ)) *
      ((1-p) * p ^ nu / v) ^ (z : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  rw [hid]
  have hpExcess : p ^ ((r : ℝ) - alpha * g₀ - mu * g₂ - mu * g₃ - mu * g₄ - nu * z) ≤ p ^ x :=
    Real.rpow_le_rpow_of_exponent_ge hp hp1.le hExcess
  have hvDim : v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) ≤ v ^ cutoff :=
    Real.rpow_le_rpow_of_exponent_ge hv hv1 hCutoff
  have hdim0 : 0 ≤ v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) := Real.rpow_nonneg hv.le _
  have hpx0 : 0 ≤ p ^ x := Real.rpow_nonneg hp.le _
  calc
    _ = (v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T) *
        p ^ ((r : ℝ) - alpha * g₀ - mu * g₂ - mu * g₃ - mu * g₄ - nu * z) := by
      dsimp [T]
      ring
    _ ≤ (v ^ ((g₂ + g₃ + g₄ + z : ℕ) : ℝ) * T) * p ^ x :=
      mul_le_mul_of_nonneg_left hpExcess (mul_nonneg hdim0 hT)
    _ ≤ (v ^ cutoff * T) * p ^ x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvDim hT) hpx0
    _ = p ^ x * v ^ cutoff * T := by ring

/-- Class-indexed excess estimate, preserving the `p^x` decay when the residual exceeds its
role charges by at least `x`. -/
theorem recordSixRole_classes_probability_tilt_excess_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y R : Finset ι) (f : ι → Fin 6) (cutoff x : ℝ) (hx : 0 ≤ x)
    (hExcess : x ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (hCutoff : cutoff ≤ (recordSixRoleResidualDimension f : ℝ)) :
    (rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
        recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
      (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
      (p : ℝ) ^ R.card /
        (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
          recordSixRoleAssignmentClass f 4) ∩ Y).card ≤
      (p : ℝ) ^ x * (v : ℝ) ^ cutoff *
        (((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4)) ^
            (recordSixRoleAssignmentClass f 1).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 2).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 2 ∩ Y).card) *
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 3).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 4).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 4 ∩ Y).card) *
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 5).card) := by
  let C₂ := recordSixRoleAssignmentClass f 2
  let C₄ := recordSixRoleAssignmentClass f 4
  have hgen := recordSixRole_generator_card_sum f
  have hdim := recordSixRoleResidualDimension_card_sum f
  have hdisj : Disjoint (C₂ ∩ Y) (C₄ ∩ Y) := by
    rw [Finset.disjoint_left]
    intro e he₂ he₄
    exact (Finset.disjoint_left.mp
      (recordSixRoleAssignmentClass_disjoint f 2 4 (by decide))
      (Finset.mem_inter.mp he₂).1 (Finset.mem_inter.mp he₄).1)
  have hUnion : ((C₂ ∪ C₄) ∩ Y) = (C₂ ∩ Y) ∪ (C₄ ∩ Y) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hO : ((C₂ ∪ C₄) ∩ Y).card = (C₂ ∩ Y).card + (C₄ ∩ Y).card := by
    rw [hUnion, Finset.card_union_of_disjoint hdisj]
  have hExcess' : x ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card - (mu : ℝ) * C₂.card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * C₄.card - (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card := by
    simpa [C₂, C₄] using hExcess
  have hCutoff' : cutoff ≤
      ((C₂.card + (recordSixRoleAssignmentClass f 3).card + C₄.card +
        (recordSixRoleAssignmentClass f 5).card : ℕ) : ℝ) := by
    simpa [hdim, C₂, C₄] using hCutoff
  have h := recordSixRole_probability_tilt_excess_bound
    (rho : ℝ) (p : ℝ) (v : ℝ) ((mu : ℝ) - 1 / 4) (mu : ℝ) (nu : ℝ)
    cutoff x (recordSixRoleAssignmentClass f 1).card C₂.card
    (recordSixRoleAssignmentClass f 3).card C₄.card
    (recordSixRoleAssignmentClass f 5).card R.card (C₂ ∩ Y).card (C₄ ∩ Y).card
    (by exact_mod_cast (show 0 < rho by decide +kernel))
    (by exact_mod_cast (show 0 < p by decide +kernel))
    (by exact_mod_cast (show p < 1 by decide +kernel))
    (by exact_mod_cast (show 0 < v by decide +kernel))
    (by exact_mod_cast (show v ≤ 1 by decide +kernel)) hx hExcess' hCutoff'
  rw [hgen, hO]
  dsimp [C₂, C₄] at h ⊢
  simpa only [Real.rpow_natCast] using h

/-- Class-indexed form of the termwise tail estimate. It rewrites the generator and
active/witness dimensions of a concrete six-role assignment and accounts for the two disjoint
tested overlaps. The hypotheses are precisely the per-assignment slack and cutoff bounds; this
is not yet an assertion that any matroid-generated assignment satisfies them. -/
theorem recordSixRole_classes_probability_tilt_tail_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y R : Finset ι) (f : ι → Fin 6) (cutoff : ℝ)
    (hSlack : 0 ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (hCutoff : cutoff ≤ (recordSixRoleResidualDimension f : ℝ)) :
    (rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
        recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
      (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
      (p : ℝ) ^ R.card /
        (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
          recordSixRoleAssignmentClass f 4) ∩ Y).card ≤
      (v : ℝ) ^ cutoff *
        (((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4)) ^
            (recordSixRoleAssignmentClass f 1).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 2).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 2 ∩ Y).card) *
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 3).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 4).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 4 ∩ Y).card) *
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 5).card) := by
  let C₂ := recordSixRoleAssignmentClass f 2
  let C₄ := recordSixRoleAssignmentClass f 4
  have hgen := recordSixRole_generator_card_sum f
  have hdim := recordSixRoleResidualDimension_card_sum f
  have hdisj : Disjoint (C₂ ∩ Y) (C₄ ∩ Y) := by
    rw [Finset.disjoint_left]
    intro e he₂ he₄
    have he₂' : e ∈ C₂ := (Finset.mem_inter.mp he₂).1
    have he₄' : e ∈ C₄ := (Finset.mem_inter.mp he₄).1
    exact (Finset.disjoint_left.mp
      (recordSixRoleAssignmentClass_disjoint f 2 4 (by decide)) he₂') he₄'
  have hUnion : ((C₂ ∪ C₄) ∩ Y) = (C₂ ∩ Y) ∪ (C₄ ∩ Y) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hO : ((C₂ ∪ C₄) ∩ Y).card = (C₂ ∩ Y).card + (C₄ ∩ Y).card := by
    rw [hUnion, Finset.card_union_of_disjoint hdisj]
  have hSlack' : 0 ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card - (mu : ℝ) * C₂.card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * C₄.card - (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card := by
    simpa [C₂, C₄] using hSlack
  have hCutoff' : cutoff ≤
      ((C₂.card + (recordSixRoleAssignmentClass f 3).card + C₄.card +
        (recordSixRoleAssignmentClass f 5).card : ℕ) : ℝ) := by
    simpa [hdim, C₂, C₄] using hCutoff
  have h := recordSixRole_probability_tilt_tail_bound
    (rho : ℝ) (p : ℝ) (v : ℝ) ((mu : ℝ) - 1 / 4) (mu : ℝ) (nu : ℝ)
    cutoff (recordSixRoleAssignmentClass f 1).card C₂.card
    (recordSixRoleAssignmentClass f 3).card C₄.card
    (recordSixRoleAssignmentClass f 5).card R.card (C₂ ∩ Y).card (C₄ ∩ Y).card
    (by exact_mod_cast (show 0 < rho by decide +kernel))
    (by exact_mod_cast (show 0 < p by decide +kernel))
    (by exact_mod_cast (show p < 1 by decide +kernel))
    (by exact_mod_cast (show 0 < v by decide +kernel))
    (by exact_mod_cast (show v ≤ 1 by decide +kernel)) hSlack' hCutoff'
  rw [hgen, hO]
  dsimp [C₂, C₄] at h ⊢
  simpa only [Real.rpow_natCast] using h

/-- Class-indexed probability bound with the tilt written as the same per-element product used
by `certified_six_role_fin_affine_tail_bound`. This is the direct fixed-assignment interface
between the seed union bound and the analytic residual-family estimate. -/
theorem recordSixRole_classes_probability_tilt_product_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y R : Finset ι) (f : ι → Fin 6) (cutoff : ℝ)
    (h5 : recordSixRoleAssignmentClass f 5 ⊆ Y)
    (hSlack : 0 ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (hCutoff : cutoff ≤ (recordSixRoleResidualDimension f : ℝ)) :
    (rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
        recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
      (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
      (p : ℝ) ^ R.card /
        (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
          recordSixRoleAssignmentClass f 4) ∩ Y).card ≤
      (v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
  have h := recordSixRole_classes_probability_tilt_tail_bound
    Y R f cutoff hSlack hCutoff
  have hprod := recordSixRoleChoiceWeight_product_overlap_card_formula
    Y ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) f
      (by exact_mod_cast (show (p : ℚ) ≠ 0 by decide +kernel)) h5
  calc
    _ ≤ (v : ℝ) ^ cutoff *
        (((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4)) ^
            (recordSixRoleAssignmentClass f 1).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 2).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 2 ∩ Y).card) *
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 3).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 4).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 4 ∩ Y).card) *
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 5).card) := h
    _ = _ := congrArg (fun x : ℝ => (v : ℝ) ^ cutoff * x) hprod.symm

/-- Product-form class excess bound, retaining the `p^x` tail factor needed for integration. -/
theorem recordSixRole_classes_probability_tilt_product_excess_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y R : Finset ι) (f : ι → Fin 6) (cutoff x : ℝ) (hx : 0 ≤ x)
    (h5 : recordSixRoleAssignmentClass f 5 ⊆ Y)
    (hExcess : x ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (hCutoff : cutoff ≤ (recordSixRoleResidualDimension f : ℝ)) :
    (rho : ℝ) ^ (((recordSixRoleAssignmentClass f 1 ∪
        recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 3 ∪
        recordSixRoleAssignmentClass f 4).card : ℕ) : ℝ) *
      (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass f 5).card *
      (p : ℝ) ^ R.card /
        (p : ℝ) ^ ((recordSixRoleAssignmentClass f 2 ∪
          recordSixRoleAssignmentClass f 4) ∩ Y).card ≤
      (p : ℝ) ^ x * (v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)) := by
  have h := recordSixRole_classes_probability_tilt_excess_bound
    Y R f cutoff x hx hExcess hCutoff
  have hprod := recordSixRoleChoiceWeight_product_overlap_card_formula
    Y ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
      ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
      ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) f
      (by exact_mod_cast (show (p : ℚ) ≠ 0 by decide +kernel)) h5
  calc
    _ ≤ (p : ℝ) ^ x * (v : ℝ) ^ cutoff *
        (((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4)) ^
            (recordSixRoleAssignmentClass f 1).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 2).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 2 ∩ Y).card) *
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 3).card *
          (((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ^
              (recordSixRoleAssignmentClass f 4).card /
            (p : ℝ) ^ (recordSixRoleAssignmentClass f 4 ∩ Y).card) *
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) ^
            (recordSixRoleAssignmentClass f 5).card) := h
    _ = _ := congrArg (fun y : ℝ => (p : ℝ) ^ x * (v : ℝ) ^ cutoff * y) hprod.symm

/-- Sum form of the class-indexed probability-to-tilt conversion. It lets a fixed finite union
bound be passed to the analytic residual-family estimate once the matroid argument establishes
the slack and cutoff conditions for each candidate. -/
theorem recordSixRole_finite_family_probability_tilt_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (F : Finset ((ι → Fin 6) × Finset ι)) (cutoff : ℝ)
    (h5 : ∀ q ∈ F, recordSixRoleAssignmentClass q.1 5 ⊆ Y)
    (hSlack : ∀ q ∈ F, 0 ≤ (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass q.1 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card)
    (hCutoff : ∀ q ∈ F, cutoff ≤ (recordSixRoleResidualDimension q.1 : ℝ)) :
    (∑ q ∈ F,
      (rho : ℝ) ^ ((recordSixRoleAssignmentClass q.1 1 ∪
          recordSixRoleAssignmentClass q.1 2 ∪ recordSixRoleAssignmentClass q.1 3 ∪
          recordSixRoleAssignmentClass q.1 4).card : ℝ) *
        (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
        (p : ℝ) ^ q.2.card /
          (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 4) ∩ Y).card) ≤
      (v : ℝ) ^ cutoff *
        (∑ q ∈ F, ∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e)) := by
  calc
    _ ≤ ∑ q ∈ F, (v : ℝ) ^ cutoff *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact recordSixRole_classes_probability_tilt_product_bound
        Y q.2 q.1 cutoff (h5 q hq) (hSlack q hq) (hCutoff q hq)
    _ = _ := by rw [← Finset.mul_sum]

/-- Assignment-dependent cutoff form. Choosing `cutoff f` to be the active/witness dimension
makes the probability-side factor exactly the factor used by the affine residual-family count. -/
theorem recordSixRole_finite_family_probability_tilt_varying_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (F : Finset ((ι → Fin 6) × Finset ι))
    (cutoff : (ι → Fin 6) → ℝ)
    (h5 : ∀ q ∈ F, recordSixRoleAssignmentClass q.1 5 ⊆ Y)
    (hSlack : ∀ q ∈ F, 0 ≤ (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass q.1 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card)
    (hCutoff : ∀ q ∈ F,
      cutoff q.1 ≤ (recordSixRoleResidualDimension q.1 : ℝ)) :
    (∑ q ∈ F,
      (rho : ℝ) ^ ((recordSixRoleAssignmentClass q.1 1 ∪
          recordSixRoleAssignmentClass q.1 2 ∪ recordSixRoleAssignmentClass q.1 3 ∪
          recordSixRoleAssignmentClass q.1 4).card : ℝ) *
        (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
        (p : ℝ) ^ q.2.card /
          (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 4) ∩ Y).card) ≤
      (∑ q ∈ F, (v : ℝ) ^ cutoff q.1 *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
  apply Finset.sum_le_sum
  intro q hq
  exact recordSixRole_classes_probability_tilt_product_bound
    Y q.2 q.1 (cutoff q.1) (h5 q hq) (hSlack q hq) (hCutoff q hq)

/-- Tail-level variant of the varying-cutoff role tilt. Filtering to candidates whose residual
excess exceeds a nonnegative threshold supplies the slack hypothesis automatically, so callers
need only prove the geometric containment and cutoff conditions on the original family. -/
theorem recordSixRole_finite_family_probability_tilt_varying_bound_filter_excess
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Finset ι) (F : Finset ((ι → Fin 6) × Finset ι))
    (cutoff : (ι → Fin 6) → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (h5 : ∀ q ∈ F,
      x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card →
      recordSixRoleAssignmentClass q.1 5 ⊆ Y)
    (hCutoff : ∀ q ∈ F,
      x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card →
      cutoff q.1 ≤ (recordSixRoleResidualDimension q.1 : ℝ)) :
    (∑ q ∈ F.filter (fun q => x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card),
      (rho : ℝ) ^ ((recordSixRoleAssignmentClass q.1 1 ∪
          recordSixRoleAssignmentClass q.1 2 ∪ recordSixRoleAssignmentClass q.1 3 ∪
          recordSixRoleAssignmentClass q.1 4).card : ℝ) *
        (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
        (p : ℝ) ^ q.2.card /
          (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 4) ∩ Y).card) ≤
      (p : ℝ) ^ x * (∑ q ∈ F.filter (fun q => x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card),
      (v : ℝ) ^ cutoff q.1 *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
  calc
    _ ≤ ∑ q ∈ F.filter (fun q => x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
          (recordSixRoleAssignmentClass q.1 1).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
          (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card),
        (p : ℝ) ^ x * ((v : ℝ) ^ cutoff q.1 *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
      apply Finset.sum_le_sum
      intro q hq
      simpa [mul_assoc] using recordSixRole_classes_probability_tilt_product_excess_bound
        Y q.2 q.1 (cutoff q.1) x hx
        (h5 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
        (le_of_lt (Finset.mem_filter.mp hq).2)
        (hCutoff q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    _ = _ := by rw [← Finset.mul_sum]

end TightCorner


