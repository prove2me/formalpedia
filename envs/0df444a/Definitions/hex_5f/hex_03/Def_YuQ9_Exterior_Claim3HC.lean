-- Prove2me | Definitions.hex_5f.hex_03.Def_YuQ9_Exterior_Claim3HC
-- name    : YuQ9_Exterior_Claim3HC
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:31:32.765419+00:00
-- url     : https://prove2.me/theorems/5f030bd5-0c88-5764-ba7e-b7bb65cdf078
-- title:
--   Upstream lift: YuQ9.Exterior.Claim3HC
-- statement:
--   Verbatim lift of the upstream file `YuQ9.Exterior.Claim3HC` from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: **Stroock–Varopoulos inequality** for `q > 1` and `u, v > 0`: The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names; no absolute-value bars were rewritten, because no card in this import closure defines its own absolute value.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_44.hex_8a.Def_YuQ9_Cert_Ball96ExtCoreSound
import Mathlib
import Mathlib

/-!
# `YuQ9.Exterior.Claim3HC`: General Bonami–Beckner `(p → q)` Hypercontractivity

Self-contained proof of the Bonami–Beckner `(p → q)` hypercontractive inequality for nonnegative
functions on the discrete hypercube `{-1, 1}^N`:
For every `1 < p ≤ q`, `0 < ρ ≤ 1` with `ρ² = (p - 1) / (q - 1)`, and every `f : (ι → Bool) → ℝ`
with `∀ x, 0 ≤ f x`:
  `(E[(T_ρ f)^q])^(1/q) ≤ (E[f^p])^(1/p)`.

Proof architecture (Gross 1975 / Bonami–Beckner tensorization):
1. `stroock_varopoulos`: `(u^{q/2} - v^{q/2})² ≤ (q² / (4 (q - 1))) (u - v)(u^{q-1} - v^{q-1})`.
2. `two_point_log_sobolev`: 2-point logarithmic Sobolev inequality via 2nd derivative.
3. `two_point_bonami_beckner`: 2-point `(p → q)` hypercontractivity along the Ornstein–Uhlenbeck
   semigroup `s ↦ (E[(T_{e^{-s}} f)^{q(s)}])^{1/q(s)}`, extended to `t = 1` by continuity.
4. `E_minkowski_rpow`: `L^r` Minkowski inequality (`r = q/p ≥ 1`) via `convexOn_rpow`.
5. `bonami_beckner_nonneg`: tensorization over `ι` via `QStab.HC.cube_induction`.
6. `bonami_beckner_indicator`: for any `{0, 1}`-valued indicator `A` with `E[A] = δ` and integer
   `k ≥ 2`, `E[(T_ρ A)^k] ≤ δ^{k / (1 + (k - 1) ρ²)}`.
-/

namespace YuQ9.Exterior

open Finset
open YuHalf.Cert

/-! ## 1. Stroock–Varopoulos Inequality -/

private lemma stroock_varopoulos_one {q x : ℝ} (hq : 1 < q) (hx : 1 ≤ x) :
    (x ^ (q / 2) - 1) ^ 2 ≤ (q ^ 2 / (4 * (q - 1))) * (x - 1) * (x ^ (q - 1) - 1) := by
  rcases hx.eq_or_lt with rfl | hx1
  · simp
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  -- For any real `c`, `F(t) = (t^{q-1} - 1)/(q-1) - (4c/q)(t^{q/2} - 1) + c²(t - 1)` has `F'(t) ≥ 0`.
  have hF_nonneg : ∀ c : ℝ,
      0 ≤ (x ^ (q - 1) - 1) / (q - 1) - (4 * c / q) * (x ^ (q / 2) - 1) + c ^ 2 * (x - 1) := by
    intro c
    let F : ℝ → ℝ := fun t =>
      (t ^ (q - 1) - 1) / (q - 1) - (4 * c / q) * (t ^ (q / 2) - 1) + c ^ 2 * (t - 1)
    have hF1 : F 1 = 0 := by simp [F]
    have hF' : ∀ t ∈ Set.Icc (1 : ℝ) x,
        HasDerivAt F ((t ^ ((q - 2) / 2) - c) ^ 2) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have h1 : HasDerivAt (fun z : ℝ => (z ^ (q - 1) - 1) / (q - 1)) (t ^ (q - 2)) t := by
        have hp := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht0.ne')).sub_const (1 : ℝ)
        refine (hp.div_const (q - 1)).congr_deriv ?_
        have hsub : q - 1 - 1 = q - 2 := by ring
        rw [hsub]; field_simp [hqm1.ne']
      have h2 : HasDerivAt (fun z : ℝ => (4 * c / q) * (z ^ (q / 2) - 1))
          (2 * c * t ^ ((q - 2) / 2)) t := by
        have hp := (Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl ht0.ne')).sub_const (1 : ℝ)
        refine (hp.const_mul (4 * c / q)).congr_deriv ?_
        have hsub : q / 2 - 1 = (q - 2) / 2 := by ring
        rw [hsub]; field_simp [hq0.ne']; ring
      have h3 : HasDerivAt (fun z : ℝ => c ^ 2 * (z - 1)) (c ^ 2) t := by
        have := ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (c ^ 2)
        simpa using this
      refine ((h1.sub h2).add h3).congr_deriv ?_
      have hsq : (t ^ ((q - 2) / 2)) ^ 2 = t ^ (q - 2) := by
        rw [← Real.rpow_natCast (t ^ ((q - 2) / 2)) 2, ← Real.rpow_mul ht0.le]
        congr 1; push_cast; ring
      linarith [show (t ^ ((q - 2) / 2) - c) ^ 2 =
        (t ^ ((q - 2) / 2)) ^ 2 - 2 * c * t ^ ((q - 2) / 2) + c ^ 2 by ring]
    have hle := le_of_hasDerivAt_nonneg hx1.le
      (fun t ht => (hF' t ht).continuousAt.continuousWithinAt)
      (fun t ht => hF' t ⟨ht.1.le, ht.2.le⟩)
      (fun t _ => sq_nonneg _)
    linarith [hF1]
  set c : ℝ := (2 / q) * (x ^ (q / 2) - 1) / (x - 1)
  have hFc := hF_nonneg c
  have hmul := mul_nonneg hFc (by positivity : (0 : ℝ) ≤ (q ^ 2 / 4) * (x - 1))
  have hid : ((x ^ (q - 1) - 1) / (q - 1) - (4 * c / q) * (x ^ (q / 2) - 1) + c ^ 2 * (x - 1)) *
      ((q ^ 2 / 4) * (x - 1)) =
      (q ^ 2 / (4 * (q - 1))) * (x - 1) * (x ^ (q - 1) - 1) - (x ^ (q / 2) - 1) ^ 2 := by
    simp only [c]
    field_simp [hq0.ne', hqm1.ne', hx1_pos.ne']
    ring
  linarith

/-- **Stroock–Varopoulos inequality** for `q > 1` and `u, v > 0`:
`(u^{q/2} - v^{q/2})² ≤ (q² / (4(q - 1))) (u - v)(u^{q-1} - v^{q-1})`. -/
lemma stroock_varopoulos {q u v : ℝ} (hq : 1 < q) (hu : 0 < u) (hv : 0 < v) :
    (u ^ (q / 2) - v ^ (q / 2)) ^ 2 ≤ (q ^ 2 / (4 * (q - 1))) * (u - v) * (u ^ (q - 1) - v ^ (q - 1)) := by
  suffices h : ∀ a b : ℝ, 0 < b → b ≤ a →
      (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤
        (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) by
    rcases le_total v u with hle | hle
    · exact h u v hv hle
    · have := h v u hu hle
      have hl : (u ^ (q / 2) - v ^ (q / 2)) ^ 2 = (v ^ (q / 2) - u ^ (q / 2)) ^ 2 := by ring
      have hr : (u - v) * (u ^ (q - 1) - v ^ (q - 1)) = (v - u) * (v ^ (q - 1) - u ^ (q - 1)) := by ring
      rw [hl, mul_assoc, hr, ← mul_assoc]; exact this
  intro a b hb hba
  have hx : 1 ≤ a / b := (one_le_div hb).mpr hba
  have h1 := stroock_varopoulos_one hq hx
  have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb q
  have hmul := mul_le_mul_of_nonneg_right h1 hbq.le
  have hlhs : ((a / b) ^ (q / 2) - 1) ^ 2 * b ^ q = (a ^ (q / 2) - b ^ (q / 2)) ^ 2 := by
    have hsq : b ^ q = (b ^ (q / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (b ^ (q / 2)) 2, ← Real.rpow_mul hb.le]
      congr 1; push_cast; ring
    have hdiv : (a / b) ^ (q / 2) * b ^ (q / 2) = a ^ (q / 2) := by
      rw [Real.div_rpow (lt_of_lt_of_le hb hba).le hb.le]
      field_simp [(Real.rpow_pos_of_pos hb (q / 2)).ne']
    rw [hsq, ← mul_pow, sub_mul, one_mul, hdiv]
  have hrhs : (q ^ 2 / (4 * (q - 1))) * (a / b - 1) * ((a / b) ^ (q - 1) - 1) * b ^ q =
      (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by
    have hsplit : b ^ q = b * b ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add hb, Real.rpow_one]
    have hdiv : (a / b) ^ (q - 1) * b ^ (q - 1) = a ^ (q - 1) := by
      rw [Real.div_rpow (lt_of_lt_of_le hb hba).le hb.le]
      field_simp [(Real.rpow_pos_of_pos hb (q - 1)).ne']
    have h1' : (a / b - 1) * b = a - b := by field_simp [hb.ne']
    have h2' : ((a / b) ^ (q - 1) - 1) * b ^ (q - 1) = a ^ (q - 1) - b ^ (q - 1) := by
      rw [sub_mul, one_mul, hdiv]
    calc (q ^ 2 / (4 * (q - 1))) * (a / b - 1) * ((a / b) ^ (q - 1) - 1) * b ^ q
        = (q ^ 2 / (4 * (q - 1))) * ((a / b - 1) * b) * (((a / b) ^ (q - 1) - 1) * b ^ (q - 1)) := by
          rw [hsplit]; ring
      _ = (q ^ 2 / (4 * (q - 1))) * (a - b) * (a ^ (q - 1) - b ^ (q - 1)) := by rw [h1', h2']
  rw [hlhs, hrhs] at hmul
  exact hmul

/-! ## 2. Two-Point Logarithmic Sobolev Inequality -/

private lemma two_point_log_sobolev_unit {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (1 + y) ^ 2 * Real.log (1 + y) + (1 - y) ^ 2 * Real.log (1 - y) -
      (1 + y ^ 2) * Real.log (1 + y ^ 2) ≤ 2 * y ^ 2 := by
  let h : ℝ → ℝ := fun t =>
    (1 + t) ^ 2 * Real.log (1 + t) + (1 - t) ^ 2 * Real.log (1 - t) -
      (1 + t ^ 2) * Real.log (1 + t ^ 2) - 2 * t ^ 2
  let h' : ℝ → ℝ := fun t =>
    2 * (1 + t) * Real.log (1 + t) - 2 * (1 - t) * Real.log (1 - t) -
      2 * t * Real.log (1 + t ^ 2) - 4 * t
  let h'' : ℝ → ℝ := fun t =>
    2 * Real.log ((1 - t ^ 2) / (1 + t ^ 2)) - 4 * t ^ 2 / (1 + t ^ 2)
  have hh0 : h 0 = 0 := by simp [h]
  have hh'0 : h' 0 = 0 := by simp [h']
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt h (h' t) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2, hy1]
    have h1t2 : 0 < 1 + t ^ 2 := by positivity
    have d1 : HasDerivAt (fun z : ℝ => (1 + z) ^ 2 * Real.log (1 + z))
        (2 * (1 + t) * Real.log (1 + t) + (1 + t)) t := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have ha : HasDerivAt (fun z : ℝ => (1 + z) ^ 2) (2 * (1 + t)) t := by
        refine (hlin.pow 2).congr_deriv ?_; ring
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + t)) t := by
        simpa using hlin.log h1pt.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1pt.ne']
    have d2 : HasDerivAt (fun z : ℝ => (1 - z) ^ 2 * Real.log (1 - z))
        (-2 * (1 - t) * Real.log (1 - t) - (1 - t)) t := by
      have hlin : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have ha : HasDerivAt (fun z : ℝ => (1 - z) ^ 2) (-2 * (1 - t)) t := by
        refine (hlin.pow 2).congr_deriv ?_; ring
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - t)) t := by
        simpa using hlin.log h1mt.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1mt.ne']; ring
    have d3 : HasDerivAt (fun z : ℝ => (1 + z ^ 2) * Real.log (1 + z ^ 2))
        (2 * t * Real.log (1 + t ^ 2) + 2 * t) t := by
      have hq : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z ^ 2)) (2 * t / (1 + t ^ 2)) t :=
        hq.log h1t2.ne'
      refine (hq.mul hb).congr_deriv ?_; field_simp [h1t2.ne']
    have d4 : HasDerivAt (fun z : ℝ => 2 * z ^ 2) (4 * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv ?_; ring
    exact (((d1.add d2).sub d3).sub d4).congr_deriv (by simp only [h']; ring)
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt h' (h'' t) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2, hy1]
    have h1t2 : 0 < 1 + t ^ 2 := by positivity
    have d1 : HasDerivAt (fun z : ℝ => 2 * (1 + z) * Real.log (1 + z))
        (2 * Real.log (1 + t) + 2) t := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have ha : HasDerivAt (fun z : ℝ => 2 * (1 + z)) 2 t := by
        simpa using hlin.const_mul (2 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + t)) t := by
        simpa using hlin.log h1pt.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1pt.ne']
    have d2 : HasDerivAt (fun z : ℝ => 2 * (1 - z) * Real.log (1 - z))
        (-2 * Real.log (1 - t) - 2) t := by
      have hlin : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have ha : HasDerivAt (fun z : ℝ => 2 * (1 - z)) (-2) t := by
        refine (hlin.const_mul (2 : ℝ)).congr_deriv ?_; ring
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - t)) t := by
        simpa using hlin.log h1mt.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1mt.ne']; ring
    have d3 : HasDerivAt (fun z : ℝ => 2 * z * Real.log (1 + z ^ 2))
        (2 * Real.log (1 + t ^ 2) + 4 * t ^ 2 / (1 + t ^ 2)) t := by
      have ha : HasDerivAt (fun z : ℝ => 2 * z) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hq : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => Real.log (1 + z ^ 2)) (2 * t / (1 + t ^ 2)) t :=
        hq.log h1t2.ne'
      refine (ha.mul hb).congr_deriv ?_; field_simp [h1t2.ne']; ring
    have d4 : HasDerivAt (fun z : ℝ => 4 * z) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    refine (((d1.sub d2).sub d3).sub d4).congr_deriv ?_
    have hlog_comb : Real.log (1 + t) + Real.log (1 - t) - Real.log (1 + t ^ 2) =
        Real.log ((1 - t ^ 2) / (1 + t ^ 2)) := by
      have hmul : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
      rw [← Real.log_mul h1pt.ne' h1mt.ne', hmul,
          ← Real.log_div (by nlinarith [ht.2, hy1]) h1t2.ne']
    simp only [h'']; linarith
  have hh'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) y, h' t ≤ 0 := by
    intro t ht
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 y := fun z hz => ⟨hz.1, le_trans hz.2 ht.2⟩
    have hle := le_of_hasDerivAt_nonneg ht.1
      (fun z hz => (hderiv2 z (hsub hz)).neg.continuousAt.continuousWithinAt)
      (fun z hz => (hderiv2 z (hsub ⟨hz.1.le, hz.2.le⟩)).neg)
      (fun z hz => by
        have hz0 : 0 ≤ z := hz.1.le
        have hz1 : z < 1 := lt_of_le_of_lt (le_trans hz.2.le ht.2) hy1
        have h1z2 : 0 < 1 + z ^ 2 := by positivity
        have hrat_pos : 0 < (1 - z ^ 2) / (1 + z ^ 2) := div_pos (by nlinarith) h1z2
        have hrat_le1 : (1 - z ^ 2) / (1 + z ^ 2) ≤ 1 := (div_le_one h1z2).mpr (by nlinarith)
        have hlog_np : Real.log ((1 - z ^ 2) / (1 + z ^ 2)) ≤ 0 := Real.log_nonpos hrat_pos.le hrat_le1
        have hq_nn : 0 ≤ 4 * z ^ 2 / (1 + z ^ 2) := by positivity
        simp only [h'']; linarith)
    change -h' 0 ≤ -h' t at hle
    linarith [hh'0]
  have hle := le_of_hasDerivAt_nonneg hy0
    (fun t ht => (hderiv1 t ht).neg.continuousAt.continuousWithinAt)
    (fun t ht => (hderiv1 t ⟨ht.1.le, ht.2.le⟩).neg)
    (fun t ht => by linarith [hh'_nonpos t ⟨ht.1.le, ht.2.le⟩])
  change -h 0 ≤ -h y at hle
  dsimp only [h] at hle hh0
  linarith

/-- **Two-point logarithmic Sobolev inequality** for all `A, B > 0`:
`(A² ln(A²) + B² ln(B²))/2 - ((A² + B²)/2) ln((A² + B²)/2) ≤ (A - B)² / 2`. -/
lemma two_point_log_sobolev {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (A ^ 2 * Real.log (A ^ 2) + B ^ 2 * Real.log (B ^ 2)) / 2 -
      ((A ^ 2 + B ^ 2) / 2) * Real.log ((A ^ 2 + B ^ 2) / 2) ≤ (A - B) ^ 2 / 2 := by
  suffices h : ∀ a b : ℝ, 0 < b → b ≤ a →
      (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
        ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 by
    rcases le_total B A with hle | hle
    · exact h A B hB hle
    · have := h B A hA hle
      have h1 : A ^ 2 * Real.log (A ^ 2) + B ^ 2 * Real.log (B ^ 2) =
          B ^ 2 * Real.log (B ^ 2) + A ^ 2 * Real.log (A ^ 2) := add_comm _ _
      have h2 : A ^ 2 + B ^ 2 = B ^ 2 + A ^ 2 := add_comm _ _
      have h3 : (A - B) ^ 2 = (B - A) ^ 2 := by ring
      rw [h1, h2, h3]; exact this
  intro a b hb hba
  have ha : 0 < a := lt_of_lt_of_le hb hba
  set m : ℝ := (a + b) / 2
  set y : ℝ := (a - b) / (a + b)
  have hm_pos : 0 < m := by simp only [m]; linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ha_eq : a = m * (1 + y) := by simp only [m, y]; field_simp [(by linarith : a + b ≠ 0)]; ring
  have hb_eq : b = m * (1 - y) := by simp only [m, y]; field_simp [(by linarith : a + b ≠ 0)]; ring
  have h1py : 0 < 1 + y := by linarith
  have h1my : 0 < 1 - y := by linarith
  have h1y2 : 0 < 1 + y ^ 2 := by positivity
  have hlogA : Real.log (a ^ 2) = 2 * Real.log m + 2 * Real.log (1 + y) := by
    rw [ha_eq, mul_pow, Real.log_mul (pow_pos hm_pos 2).ne' (pow_pos h1py 2).ne',
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hlogB : Real.log (b ^ 2) = 2 * Real.log m + 2 * Real.log (1 - y) := by
    rw [hb_eq, mul_pow, Real.log_mul (pow_pos hm_pos 2).ne' (pow_pos h1my 2).ne',
      Real.log_pow, Real.log_pow]; push_cast; ring
  have havg : (a ^ 2 + b ^ 2) / 2 = m ^ 2 * (1 + y ^ 2) := by rw [ha_eq, hb_eq]; ring
  have hlogAvg : Real.log ((a ^ 2 + b ^ 2) / 2) = 2 * Real.log m + Real.log (1 + y ^ 2) := by
    rw [havg, Real.log_mul (pow_pos hm_pos 2).ne' h1y2.ne', Real.log_pow]; push_cast; ring
  have hunit := two_point_log_sobolev_unit hy0 hy1
  have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg m)
  rw [hlogA, hlogB, hlogAvg, havg]
  have hdiff : (a - b) ^ 2 / 2 = m ^ 2 * (2 * y ^ 2) := by rw [ha_eq, hb_eq]; ring
  have hlhs : (a ^ 2 * (2 * Real.log m + 2 * Real.log (1 + y)) +
        b ^ 2 * (2 * Real.log m + 2 * Real.log (1 - y))) / 2 -
        m ^ 2 * (1 + y ^ 2) * (2 * Real.log m + Real.log (1 + y ^ 2)) =
      m ^ 2 * ((1 + y) ^ 2 * Real.log (1 + y) + (1 - y) ^ 2 * Real.log (1 - y) -
        (1 + y ^ 2) * Real.log (1 + y ^ 2)) := by
    rw [ha_eq, hb_eq]; ring
  rw [hlhs, hdiff]; exact hmul

/-! ## 3. Two-Point Bonami–Beckner `(p → q)` Hypercontractivity -/

private lemma two_point_bonami_beckner_interior {p q ρ t : ℝ}
    (hp : 1 < p) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrel : ρ ^ 2 = (p - 1) / (q - 1)) (hq1 : 1 < q)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2) ^ (1 / q) ≤
      (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (1 / p) := by
  set s₀ : ℝ := -Real.log ρ
  have hs₀ : 0 ≤ s₀ := by
    simp only [s₀]
    linarith [Real.log_nonpos hρ0.le hρ1]
  let Q : ℝ → ℝ := fun s => 1 + (p - 1) * Real.exp (2 * s)
  let u : ℝ → ℝ := fun s => 1 + Real.exp (-s) * t
  let v : ℝ → ℝ := fun s => 1 - Real.exp (-s) * t
  let S : ℝ → ℝ := fun s =>
    (Real.exp (Q s * Real.log (u s)) + Real.exp (Q s * Real.log (v s))) / 2
  let L : ℝ → ℝ := fun s => Real.log (S s) / Q s
  have hQ_gt1 : ∀ s : ℝ, 1 < Q s := fun s => by
    simp only [Q]; linarith [mul_pos (by linarith : 0 < p - 1) (Real.exp_pos (2 * s))]
  have hQ0 : Q 0 = p := by simp [Q]
  have hQs₀ : Q s₀ = q := by
    have hexp2 : Real.exp (2 * s₀) = (ρ ^ 2)⁻¹ := by
      simp only [s₀]
      rw [show 2 * -Real.log ρ = -(2 * Real.log ρ) by ring, Real.exp_neg,
        show 2 * Real.log ρ = ((2 : ℕ) : ℝ) * Real.log ρ by push_cast; ring,
        ← Real.log_pow, Real.exp_log (pow_pos hρ0 2)]
    simp only [Q, hexp2, hrel]
    have hqm1 : q - 1 ≠ 0 := by linarith
    have hpm1 : p - 1 ≠ 0 := by linarith
    field_simp [hqm1, hpm1]; ring
  have hu_pos : ∀ s ≥ 0, 0 < u s := fun s _ => by
    simp only [u]; positivity
  have hv_pos : ∀ s ≥ 0, 0 < v s := fun s hs => by
    have hexp_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : Real.exp (-s) * t < 1 := by nlinarith [Real.exp_pos (-s)]
    simp only [v]; linarith
  have hS_pos : ∀ s : ℝ, 0 < S s := fun s => by simp only [S]; positivity
  have hu0 : u 0 = 1 + t := by simp [u]
  have hv0 : v 0 = 1 - t := by simp [v]
  have hus₀ : u s₀ = 1 + ρ * t := by
    simp only [u, s₀, neg_neg, Real.exp_log hρ0]
  have hvs₀ : v s₀ = 1 - ρ * t := by
    simp only [v, s₀, neg_neg, Real.exp_log hρ0]
  -- Derivative of `-L` is nonnegative on `[0, s₀]`.
  have hL_deriv : ∀ s ∈ Set.Icc (0 : ℝ) s₀,
      HasDerivAt (fun z => -L z)
        (-((2 * (Q s - 1) * ((u s ^ Q s * Real.log (u s ^ Q s) +
              v s ^ Q s * Real.log (v s ^ Q s)) / 2 - S s * Real.log (S s)) -
            (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1))) /
          (Q s ^ 2 * S s))) s := by
    intro s hs
    have hus : 0 < u s := hu_pos s hs.1
    have hvs : 0 < v s := hv_pos s hs.1
    have hQs : 0 < Q s := by linarith [hQ_gt1 s]
    have hSs : 0 < S s := hS_pos s
    have hQ' : HasDerivAt Q (2 * (Q s - 1)) s := by
      have he : HasDerivAt (fun z : ℝ => Real.exp (2 * z)) (Real.exp (2 * s) * 2) s :=
        (Real.hasDerivAt_exp (2 * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (2 : ℝ))
      refine ((he.const_mul (p - 1)).const_add (1 : ℝ)).congr_deriv ?_
      simp only [Q]; ring
    have hu' : HasDerivAt u (-(Real.exp (-s) * t)) s := by
      have hneg : HasDerivAt (fun z : ℝ => -z) (-1) s := (hasDerivAt_id s).neg
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s hneg).congr_deriv (by ring)
      refine ((he.mul_const t).const_add (1 : ℝ)).congr_deriv ?_; ring
    have hv' : HasDerivAt v (Real.exp (-s) * t) s := by
      have hneg : HasDerivAt (fun z : ℝ => -z) (-1) s := (hasDerivAt_id s).neg
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s hneg).congr_deriv (by ring)
      refine ((he.mul_const t).const_sub (1 : ℝ)).congr_deriv ?_; ring
    have hpu : Real.exp (Q s * Real.log (u s)) = u s ^ Q s := by
      rw [Real.rpow_def_of_pos hus, mul_comm]
    have hpv : Real.exp (Q s * Real.log (v s)) = v s ^ Q s := by
      rw [Real.rpow_def_of_pos hvs, mul_comm]
    have hdu : HasDerivAt (fun z => Real.exp (Q z * Real.log (u z)))
        (u s ^ Q s * (2 * (Q s - 1) * Real.log (u s) - Q s * (Real.exp (-s) * t) / u s)) s := by
      have hlog := hu'.log hus.ne'
      have hprod := hQ'.mul hlog
      refine ((Real.hasDerivAt_exp _).comp s hprod).congr_deriv ?_
      simp only [Pi.mul_apply, hpu]; field_simp [hus.ne']; ring
    have hdv : HasDerivAt (fun z => Real.exp (Q z * Real.log (v z)))
        (v s ^ Q s * (2 * (Q s - 1) * Real.log (v s) + Q s * (Real.exp (-s) * t) / v s)) s := by
      have hlog := hv'.log hvs.ne'
      have hprod := hQ'.mul hlog
      refine ((Real.hasDerivAt_exp _).comp s hprod).congr_deriv ?_
      simp only [Pi.mul_apply, hpv]; field_simp [hvs.ne']
    have hS' : HasDerivAt S
        ((u s ^ Q s * (2 * (Q s - 1) * Real.log (u s) - Q s * (Real.exp (-s) * t) / u s) +
          v s ^ Q s * (2 * (Q s - 1) * Real.log (v s) + Q s * (Real.exp (-s) * t) / v s)) / 2) s :=
      (hdu.add hdv).div_const 2
    have hlogS' := hS'.log hSs.ne'
    have hL' := (hlogS'.div hQ' hQs.ne').neg
    refine hL'.congr_deriv ?_
    have hu_qm1 : u s ^ Q s / u s = u s ^ (Q s - 1) := by
      rw [Real.rpow_sub hus, Real.rpow_one]
    have hv_qm1 : v s ^ Q s / v s = v s ^ (Q s - 1) := by
      rw [Real.rpow_sub hvs, Real.rpow_one]
    have hloguQ : Real.log (u s ^ Q s) = Q s * Real.log (u s) := Real.log_rpow hus (Q s)
    have hlogvQ : Real.log (v s ^ Q s) = Q s * Real.log (v s) := Real.log_rpow hvs (Q s)
    have huv_diff : u s - v s = 2 * (Real.exp (-s) * t) := by simp only [u, v]; ring
    have hstep1 : u s ^ Q s * (Q s * (Real.exp (-s) * t) / u s) =
        Q s * (Real.exp (-s) * t) * u s ^ (Q s - 1) := by
      rw [← hu_qm1]; ring
    have hstep2 : v s ^ Q s * (Q s * (Real.exp (-s) * t) / v s) =
        Q s * (Real.exp (-s) * t) * v s ^ (Q s - 1) := by
      rw [← hv_qm1]; ring
    have hclean1 : u s ^ Q s * (2 * (Q s - 1) * Real.log (u s) - Q s * (Real.exp (-s) * t) / u s) =
        2 * (Q s - 1) * u s ^ Q s * Real.log (u s) - Q s * (Real.exp (-s) * t) * u s ^ (Q s - 1) := by
      rw [mul_sub, hstep1]; ring
    have hclean2 : v s ^ Q s * (2 * (Q s - 1) * Real.log (v s) + Q s * (Real.exp (-s) * t) / v s) =
        2 * (Q s - 1) * v s ^ Q s * Real.log (v s) + Q s * (Real.exp (-s) * t) * v s ^ (Q s - 1) := by
      rw [mul_add, hstep2]; ring
    rw [hloguQ, hlogvQ, huv_diff, hclean1, hclean2]
    field_simp [hQs.ne', hSs.ne']
    ring
  have hnegL_le := le_of_hasDerivAt_nonneg hs₀
    (fun s hs => (hL_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hL_deriv s ⟨hs.1.le, hs.2.le⟩)
    (fun s hs => by
      have hus : 0 < u s := hu_pos s hs.1.le
      have hvs : 0 < v s := hv_pos s hs.1.le
      have hQgt : 1 < Q s := hQ_gt1 s
      have hQs : 0 < Q s := by linarith
      have hSs : 0 < S s := hS_pos s
      set A : ℝ := u s ^ (Q s / 2)
      set B : ℝ := v s ^ (Q s / 2)
      have hA : 0 < A := Real.rpow_pos_of_pos hus _
      have hB : 0 < B := Real.rpow_pos_of_pos hvs _
      have hA2 : A ^ 2 = u s ^ Q s := by
        simp only [A, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hus.le]; congr 1; push_cast; ring
      have hB2 : B ^ 2 = v s ^ Q s := by
        simp only [B, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hvs.le]; congr 1; push_cast; ring
      have hS_eq : S s = (A ^ 2 + B ^ 2) / 2 := by
        simp only [S, hA2, hB2, Real.rpow_def_of_pos hus, Real.rpow_def_of_pos hvs, mul_comm]
      have hlsi := two_point_log_sobolev hA hB
      rw [← hS_eq, hA2, hB2] at hlsi
      have hsv := stroock_varopoulos hQgt hus hvs
      have hnum_np : 2 * (Q s - 1) * ((u s ^ Q s * Real.log (u s ^ Q s) +
            v s ^ Q s * Real.log (v s ^ Q s)) / 2 - S s * Real.log (S s)) -
          (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1)) ≤ 0 := by
        have h1 : 2 * (Q s - 1) * ((u s ^ Q s * Real.log (u s ^ Q s) +
              v s ^ Q s * Real.log (v s ^ Q s)) / 2 - S s * Real.log (S s)) ≤
            (Q s - 1) * (A - B) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hlsi (by linarith : 0 ≤ 2 * (Q s - 1))
          linarith
        have h2 : (Q s - 1) * (A - B) ^ 2 ≤
            (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1)) := by
          have := mul_le_mul_of_nonneg_left hsv (by linarith : 0 ≤ Q s - 1)
          have hrhs : (Q s - 1) * ((Q s ^ 2 / (4 * (Q s - 1))) * (u s - v s) *
              (u s ^ (Q s - 1) - v s ^ (Q s - 1))) =
              (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1)) := by
            field_simp [(by linarith : Q s - 1 ≠ 0)]
          linarith
        linarith
      have hdiv_np : (2 * (Q s - 1) * ((u s ^ Q s * Real.log (u s ^ Q s) +
            v s ^ Q s * Real.log (v s ^ Q s)) / 2 - S s * Real.log (S s)) -
          (Q s ^ 2 / 4) * (u s - v s) * (u s ^ (Q s - 1) - v s ^ (Q s - 1))) /
          (Q s ^ 2 * S s) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity)
      linarith)
  have hLs₀_le : L s₀ ≤ L 0 := by linarith
  have hexp := Real.exp_le_exp.mpr hLs₀_le
  have hS0 : S 0 = ((1 + t) ^ p + (1 - t) ^ p) / 2 := by
    simp only [S, hQ0, hu0, hv0]
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + t),
        Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 - t)]
    ring_nf
  have hSs₀ : S s₀ = ((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2 := by
    simp only [S, hQs₀, hus₀, hvs₀]
    rw [Real.rpow_def_of_pos (by nlinarith : (0 : ℝ) < 1 + ρ * t),
        Real.rpow_def_of_pos (by nlinarith : (0 : ℝ) < 1 - ρ * t)]
    ring_nf
  have hlhs_eq : Real.exp (L s₀) = (((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2) ^ (1 / q) := by
    simp only [L, hQs₀]
    rw [← hSs₀, Real.rpow_def_of_pos (hS_pos s₀)]
    congr 1; ring
  have hrhs_eq : Real.exp (L 0) = (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (1 / p) := by
    simp only [L, hQ0]
    rw [← hS0, Real.rpow_def_of_pos (hS_pos 0)]
    congr 1; ring
  rwa [hlhs_eq, hrhs_eq] at hexp

/-- **Two-point Bonami–Beckner `(p → q)` hypercontractivity** for all `X, Y ≥ 0`:
if `1 < p`, `1 < q`, `0 < ρ ≤ 1`, and `ρ² = (p - 1) / (q - 1)`, then
`((((1+ρ)/2 X + (1-ρ)/2 Y)^q + ((1-ρ)/2 X + (1+ρ)/2 Y)^q) / 2)^{1/q} ≤ ((X^p + Y^p) / 2)^{1/p}`. -/
lemma two_point_bonami_beckner {p q ρ X Y : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrel : ρ ^ 2 = (p - 1) / (q - 1)) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((((1 + ρ) / 2 * X + (1 - ρ) / 2 * Y) ^ q +
      ((1 - ρ) / 2 * X + (1 + ρ) / 2 * Y) ^ q) / 2) ^ (1 / q) ≤
    ((X ^ p + Y ^ p) / 2) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  -- First establish the unit-scale form for all `t ∈ [0, 1]` (including `t = 1` by continuity).
  have hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2) ^ (1 / q) ≤
        (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (1 / p) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | ht1
    · -- Extend `t → 1⁻` along the sequence `t_n = 1 - 1 / (n + 2) ∈ [0, 1)`.
      let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine hc.congr fun n => ?_
          simp only [Function.comp_apply]; push_cast; ring
        simpa [seq] using tendsto_const_nhds.sub h1
      have hcontL : Continuous (fun z : ℝ => (((1 + ρ * z) ^ q + (1 - ρ * z) ^ q) / 2) ^ (1 / q)) := by
        have h1 : Continuous (fun z : ℝ => (1 + ρ * z) ^ q) :=
          (continuous_const.add (continuous_const.mul continuous_id)).rpow_const (fun _ => Or.inr hq0.le)
        have h2 : Continuous (fun z : ℝ => (1 - ρ * z) ^ q) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const (fun _ => Or.inr hq0.le)
        exact ((h1.add h2).div_const 2).rpow_const (fun _ => Or.inr (div_nonneg zero_le_one hq0.le))
      have hcontR : Continuous (fun z : ℝ => (((1 + z) ^ p + (1 - z) ^ p) / 2) ^ (1 / p)) := by
        have h1 : Continuous (fun z : ℝ => (1 + z) ^ p) :=
          (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hp0.le)
        have h2 : Continuous (fun z : ℝ => (1 - z) ^ p) :=
          (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hp0.le)
        exact ((h1.add h2).div_const 2).rpow_const (fun _ => Or.inr (div_nonneg zero_le_one hp0.le))
      have hle_seq : ∀ n : ℕ,
          (((1 + ρ * seq n) ^ q + (1 - ρ * seq n) ^ q) / 2) ^ (1 / q) ≤
            (((1 + seq n) ^ p + (1 - seq n) ^ p) / 2) ^ (1 / p) := fun n => by
        refine two_point_bonami_beckner_interior hp hρ0 hρ1 hrel hq ?_ ?_
        · simp only [seq]
          have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          linarith
        · simp only [seq]
          have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      exact le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq_tend)
        (hcontR.continuousAt.tendsto.comp hseq_tend) (Filter.Eventually.of_forall hle_seq)
    · exact two_point_bonami_beckner_interior hp hρ0 hρ1 hrel hq ht.1 ht1
  -- Reduce general `X, Y ≥ 0` to `X + Y = 0` or `m = (X + Y)/2 > 0`.
  rcases eq_or_lt_of_le (add_nonneg hX hY) with hXY0 | hXY_pos
  · have hX0 : X = 0 := by linarith
    have hY0 : Y = 0 := by linarith
    rw [hX0, hY0]
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne',
      Real.zero_rpow (inv_ne_zero hp0.ne'), Real.zero_rpow (inv_ne_zero hq0.ne')]
  -- WLOG `Y ≤ X` by symmetry of both sides.
  suffices hsym : ∀ a b : ℝ, 0 ≤ b → b ≤ a → 0 < a + b →
      ((((1 + ρ) / 2 * a + (1 - ρ) / 2 * b) ^ q +
        ((1 - ρ) / 2 * a + (1 + ρ) / 2 * b) ^ q) / 2) ^ (1 / q) ≤
      ((a ^ p + b ^ p) / 2) ^ (1 / p) by
    rcases le_total Y X with hle | hle
    · exact hsym X Y hY hle hXY_pos
    · have := hsym Y X hX hle (by linarith)
      have h1 : (1 + ρ) / 2 * X + (1 - ρ) / 2 * Y = (1 - ρ) / 2 * Y + (1 + ρ) / 2 * X := by ring
      have h2 : (1 - ρ) / 2 * X + (1 + ρ) / 2 * Y = (1 + ρ) / 2 * Y + (1 - ρ) / 2 * X := by ring
      rw [h1, h2, add_comm (((1 - ρ) / 2 * Y + (1 + ρ) / 2 * X) ^ q), add_comm (X ^ p)]
      exact this
  intro a b hb hba hab
  set m : ℝ := (a + b) / 2
  set t : ℝ := (a - b) / (a + b)
  have hm_pos : 0 < m := by simp only [m]; linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hab.le
  have ht1 : t ≤ 1 := (div_le_one hab).mpr (by linarith)
  have ha_eq : a = m * (1 + t) := by simp only [m, t]; field_simp [hab.ne']; ring
  have hb_eq : b = m * (1 - t) := by simp only [m, t]; field_simp [hab.ne']; ring
  have hc1 : (1 + ρ) / 2 * a + (1 - ρ) / 2 * b = m * (1 + ρ * t) := by rw [ha_eq, hb_eq]; ring
  have hc2 : (1 - ρ) / 2 * a + (1 + ρ) / 2 * b = m * (1 - ρ * t) := by rw [ha_eq, hb_eq]; ring
  have hL : ((((1 + ρ) / 2 * a + (1 - ρ) / 2 * b) ^ q +
      ((1 - ρ) / 2 * a + (1 + ρ) / 2 * b) ^ q) / 2) ^ (1 / q) =
      m * (((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2) ^ (1 / q) := by
    have hnn_inner : 0 ≤ ((1 + ρ * t) ^ q + (1 - ρ * t) ^ q) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by nlinarith) _) (Real.rpow_nonneg (by nlinarith) _)) (by norm_num)
    rw [hc1, hc2, Real.mul_rpow hm_pos.le (by nlinarith), Real.mul_rpow hm_pos.le (by nlinarith),
      ← mul_add, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hnn_inner,
      ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hR : ((a ^ p + b ^ p) / 2) ^ (1 / p) =
      m * (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (1 / p) := by
    have hnn_inner : 0 ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)) (by norm_num)
    rw [ha_eq, hb_eq, Real.mul_rpow hm_pos.le (by linarith), Real.mul_rpow hm_pos.le (by linarith),
      ← mul_add, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hnn_inner,
      ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left (hunit t ⟨ht0, ht1⟩) hm_pos.le

/-! ## 4. `L^r` Minkowski Inequality (`r ≥ 1`) on the Discrete Cube -/

/-- Minkowski's inequality in `L^r` (`r ≥ 1`) for nonnegative functions on `α → Bool`:
`(E[(U + V)^r])^(1/r) ≤ (E[U^r])^(1/r) + (E[V^r])^(1/r)`. -/
lemma E_minkowski_rpow {α : Type*} [Fintype α] [DecidableEq α] {r : ℝ} (hr : 1 ≤ r)
    {U V : (α → Bool) → ℝ} (hU : ∀ x, 0 ≤ U x) (hV : ∀ x, 0 ≤ V x) :
    QStab.E (fun x => (U x + V x) ^ r) ^ (1 / r) ≤
      QStab.E (fun x => U x ^ r) ^ (1 / r) + QStab.E (fun x => V x ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  set A : ℝ := QStab.E (fun x => U x ^ r) ^ (1 / r)
  set B : ℝ := QStab.E (fun x => V x ^ r) ^ (1 / r)
  have hEU_nn : 0 ≤ QStab.E (fun x => U x ^ r) := QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (hU x) _
  have hEV_nn : 0 ≤ QStab.E (fun x => V x ^ r) := QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (hV x) _
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hEU_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hEV_nn _
  have hAr : A ^ r = QStab.E (fun x => U x ^ r) := by
    simp only [A, ← Real.rpow_mul hEU_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hBr : B ^ r = QStab.E (fun x => V x ^ r) := by
    simp only [B, ← Real.rpow_mul hEV_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hEU0 : QStab.E (fun x => U x ^ r) = 0 := by rw [← hAr, ← hA0, Real.zero_rpow hr0.ne']
    have hU0 : ∀ x, U x = 0 := fun x => by
      have hx := QStab.HC.eq_zero_of_E_nonpos (fun y => Real.rpow_nonneg (hU y) r) hEU0.le x
      by_contra hne
      have hpos : 0 < U x := lt_of_le_of_ne (hU x) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos r).ne' hx
    have hfun : (fun x => (U x + V x) ^ r) = fun x => V x ^ r := funext fun x => by simp [hU0 x]
    rw [hfun, ← hA0, zero_add]
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · have hEV0 : QStab.E (fun x => V x ^ r) = 0 := by rw [← hBr, ← hB0, Real.zero_rpow hr0.ne']
    have hV0 : ∀ x, V x = 0 := fun x => by
      have hx := QStab.HC.eq_zero_of_E_nonpos (fun y => Real.rpow_nonneg (hV y) r) hEV0.le x
      by_contra hne
      have hpos : 0 < V x := lt_of_le_of_ne (hV x) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos r).ne' hx
    have hfun : (fun x => (U x + V x) ^ r) = fun x => U x ^ r := funext fun x => by simp [hV0 x]
    rw [hfun, ← hB0, add_zero]
  -- Now `A > 0` and `B > 0`: apply `convexOn_rpow hr` with `θ = A / (A + B)`.
  have hAB : 0 < A + B := add_pos hA_pos hB_pos
  set θ : ℝ := A / (A + B)
  have hθ0 : 0 ≤ θ := div_nonneg hA_pos.le hAB.le
  have h1mθ0 : 0 ≤ 1 - θ := by
    simp only [θ]; rw [sub_nonneg]; exact (div_le_one hAB).mpr (by linarith)
  have hpt : ∀ x, ((U x + V x) / (A + B)) ^ r ≤ θ * (U x / A) ^ r + (1 - θ) * (V x / B) ^ r := by
    intro x
    have hcomb : (U x + V x) / (A + B) = θ * (U x / A) + (1 - θ) * (V x / B) := by
      simp only [θ]; field_simp [hA_pos.ne', hB_pos.ne', hAB.ne']; ring
    rw [hcomb]
    simpa only [smul_eq_mul] using
      (convexOn_rpow hr).2 (div_nonneg (hU x) hA_pos.le) (div_nonneg (hV x) hB_pos.le)
        hθ0 h1mθ0 (by ring)
  have hE_le1 : QStab.E (fun x => ((U x + V x) / (A + B)) ^ r) ≤ 1 := by
    calc QStab.E (fun x => ((U x + V x) / (A + B)) ^ r)
        ≤ QStab.E (fun x => θ * (U x / A) ^ r + (1 - θ) * (V x / B) ^ r) := QStab.E_mono hpt
      _ = θ * QStab.E (fun x => (U x / A) ^ r) + (1 - θ) * QStab.E (fun x => (V x / B) ^ r) := by
          rw [QStab.E_add, QStab.E_smul, QStab.E_smul]
      _ = θ * 1 + (1 - θ) * 1 := by
          have h1 : QStab.E (fun x => (U x / A) ^ r) = 1 := by
            have heq : (fun x => (U x / A) ^ r) = fun x => (A ^ r)⁻¹ * U x ^ r := funext fun x => by
              rw [Real.div_rpow (hU x) hA_pos.le, div_eq_inv_mul]
            rw [heq, QStab.E_smul, ← hAr, inv_mul_cancel₀ (Real.rpow_pos_of_pos hA_pos r).ne']
          have h2 : QStab.E (fun x => (V x / B) ^ r) = 1 := by
            have heq : (fun x => (V x / B) ^ r) = fun x => (B ^ r)⁻¹ * V x ^ r := funext fun x => by
              rw [Real.div_rpow (hV x) hB_pos.le, div_eq_inv_mul]
            rw [heq, QStab.E_smul, ← hBr, inv_mul_cancel₀ (Real.rpow_pos_of_pos hB_pos r).ne']
          rw [h1, h2]
      _ = 1 := by ring
  have hE_le : QStab.E (fun x => (U x + V x) ^ r) ≤ (A + B) ^ r := by
    have heq : QStab.E (fun x => ((U x + V x) / (A + B)) ^ r) =
        ((A + B) ^ r)⁻¹ * QStab.E (fun x => (U x + V x) ^ r) := by
      rw [← QStab.E_smul]
      congr 1; funext x
      rw [Real.div_rpow (add_nonneg (hU x) (hV x)) hAB.le, div_eq_inv_mul]
    rw [heq] at hE_le1
    have hABr : 0 < (A + B) ^ r := Real.rpow_pos_of_pos hAB r
    have := mul_le_mul_of_nonneg_left hE_le1 hABr.le
    rwa [mul_inv_cancel_left₀ hABr.ne', mul_one] at this
  calc QStab.E (fun x => (U x + V x) ^ r) ^ (1 / r)
      ≤ ((A + B) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (add_nonneg (hU x) (hV x)) _)
          hE_le (by positivity)
    _ = A + B := by rw [← Real.rpow_mul hAB.le, mul_one_div_cancel hr0.ne', Real.rpow_one]

/-! ## 5. Tensorization on the Hypercube and Forward Indicator Hypercontractivity -/

private lemma T_nonneg {α : Type*} [Fintype α] [DecidableEq α] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : α → Bool) :
    0 ≤ QStab.T ρ f x := by
  unfold QStab.T
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (hf y)
  refine Finset.prod_nonneg fun i _ => ?_
  unfold QStab.kfac
  split_ifs <;> linarith

/-- **General Bonami–Beckner `(p → q)` hypercontractivity** for nonnegative functions on `ι → Bool`:
if `1 < p ≤ q`, `0 < ρ ≤ 1`, and `ρ² = (p - 1) / (q - 1)`, then
`(E[(T_ρ f)^q])^(1/q) ≤ (E[f^p])^(1/p)`. -/
theorem bonami_beckner_nonneg {p q ρ : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrel : ρ ^ 2 = (p - 1) / (q - 1))
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    QStab.E (fun x => QStab.T ρ f x ^ q) ^ (1 / q) ≤
      QStab.E (fun x => f x ^ p) ^ (1 / p) := by
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  revert f hf
  refine QStab.HC.cube_induction (P := fun β [Fintype β] [DecidableEq β] =>
    ∀ f : (β → Bool) → ℝ, (∀ x, 0 ≤ f x) →
      QStab.E (fun x => QStab.T ρ f x ^ q) ^ (1 / q) ≤
        QStab.E (fun x => f x ^ p) ^ (1 / p)) ?_ ?_ ?_ ι
  · intro β γ _ _ _ _ e hβ f hf
    have h1 := hβ (fun y => f (y ∘ e.symm)) (fun y => hf _)
    rw [show (fun x => QStab.T ρ (fun y => f (y ∘ e.symm)) x ^ q) =
        (fun x => QStab.T ρ f (x ∘ e.symm) ^ q) from
      funext fun x => by rw [QStab.HC.T_comp_equiv e ρ f x]] at h1
    rwa [QStab.HC.E_comp_equiv e (fun z => QStab.T ρ f z ^ q),
         QStab.HC.E_comp_equiv e (fun z => f z ^ p)] at h1
  · intro β _ _ _ f hf
    have h0 : 0 ≤ f (fun _ => true) := hf _
    rw [QStab.HC.E_of_isEmpty _ (fun _ => true), QStab.HC.E_of_isEmpty _ (fun _ => true),
        QStab.HC.T_of_isEmpty, ← Real.rpow_mul h0, ← Real.rpow_mul h0,
        mul_one_div_cancel hq0.ne', mul_one_div_cancel hp0.ne']
  · intro β _ _ ih f hf
    let u : (β → Bool) → ℝ := fun y => f (QStab.HC.ocons true y)
    let v : (β → Bool) → ℝ := fun y => f (QStab.HC.ocons false y)
    have hu_nn : ∀ y, 0 ≤ u y := fun y => hf _
    have hv_nn : ∀ y, 0 ≤ v y := fun y => hf _
    have hTu_nn : ∀ y, 0 ≤ QStab.T ρ u y := T_nonneg hρ0.le hρ1 hu_nn
    have hTv_nn : ∀ y, 0 ≤ QStab.T ρ v y := T_nonneg hρ0.le hρ1 hv_nn
    have hT_true : ∀ y, QStab.T ρ f (QStab.HC.ocons true y) =
        (1 + ρ) / 2 * QStab.T ρ u y + (1 - ρ) / 2 * QStab.T ρ v y := by
      intro y
      rw [QStab.HC.T_option]
      have h1 : (fun z => (f (QStab.HC.ocons true z) + f (QStab.HC.ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * u z + (1 / 2 : ℝ) * v z := funext fun z => by simp only [u, v]; ring
      have h2 : (fun z => (f (QStab.HC.ocons true z) - f (QStab.HC.ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * u z + (-(1 / 2 : ℝ)) * v z := funext fun z => by simp only [u, v]; ring
      rw [h1, h2, QStab.T_add, QStab.T_add]
      simp_rw [QStab.T_smul]
      simp only [QStab.sgn, if_true]; ring
    have hT_false : ∀ y, QStab.T ρ f (QStab.HC.ocons false y) =
        (1 - ρ) / 2 * QStab.T ρ u y + (1 + ρ) / 2 * QStab.T ρ v y := by
      intro y
      rw [QStab.HC.T_option]
      have h1 : (fun z => (f (QStab.HC.ocons true z) + f (QStab.HC.ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * u z + (1 / 2 : ℝ) * v z := funext fun z => by simp only [u, v]; ring
      have h2 : (fun z => (f (QStab.HC.ocons true z) - f (QStab.HC.ocons false z)) / 2) =
          fun z => (1 / 2 : ℝ) * u z + (-(1 / 2 : ℝ)) * v z := funext fun z => by simp only [u, v]; ring
      rw [h1, h2, QStab.T_add, QStab.T_add]
      simp_rw [QStab.T_smul]
      simp only [QStab.sgn, Bool.false_eq_true, if_false]; ring
    set r : ℝ := q / p
    have hr1 : 1 ≤ r := (one_le_div hp0).mpr hpq
    have hr0 : 0 < r := by linarith
    -- Pointwise 2-point Bonami–Beckner raised to power `q`:
    have hpt : ∀ y, (QStab.T ρ f (QStab.HC.ocons true y) ^ q +
        QStab.T ρ f (QStab.HC.ocons false y) ^ q) / 2 ≤
        ((QStab.T ρ u y ^ p + QStab.T ρ v y ^ p) / 2) ^ r := by
      intro y
      rw [hT_true y, hT_false y]
      have h2pt := two_point_bonami_beckner hp hq hρ0 hρ1 hrel (hTu_nn y) (hTv_nn y)
      have hnn1 : 0 ≤ (((1 + ρ) / 2 * QStab.T ρ u y + (1 - ρ) / 2 * QStab.T ρ v y) ^ q +
          ((1 - ρ) / 2 * QStab.T ρ u y + (1 + ρ) / 2 * QStab.T ρ v y) ^ q) / 2 := by
        have ha : 0 ≤ (1 + ρ) / 2 * QStab.T ρ u y + (1 - ρ) / 2 * QStab.T ρ v y := by
          have : 0 ≤ 1 - ρ := by linarith
          positivity [hTu_nn y, hTv_nn y]
        have hb : 0 ≤ (1 - ρ) / 2 * QStab.T ρ u y + (1 + ρ) / 2 * QStab.T ρ v y := by
          have : 0 ≤ 1 - ρ := by linarith
          positivity [hTu_nn y, hTv_nn y]
        exact div_nonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) (by norm_num)
      have hnn2 : 0 ≤ (QStab.T ρ u y ^ p + QStab.T ρ v y ^ p) / 2 :=
        div_nonneg (add_nonneg (Real.rpow_nonneg (hTu_nn y) _) (Real.rpow_nonneg (hTv_nn y) _)) (by norm_num)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn1 _) h2pt hq0.le
      rw [← Real.rpow_mul hnn1, one_div_mul_cancel hq0.ne', Real.rpow_one,
          ← Real.rpow_mul hnn2, one_div_mul_eq_div] at hpow
      exact hpow
    -- Average over `y` and apply Minkowski in `L^r` (`r = q/p ≥ 1`).
    have hE_q : QStab.E (fun x => QStab.T ρ f x ^ q) ≤
        QStab.E (fun y => ((QStab.T ρ u y ^ p / 2) + (QStab.T ρ v y ^ p / 2)) ^ r) := by
      rw [QStab.HC.E_option, QStab.HC.E_half_add]
      refine QStab.E_mono fun y => ?_
      have h := hpt y
      rwa [show (QStab.T ρ u y ^ p + QStab.T ρ v y ^ p) / 2 =
        QStab.T ρ u y ^ p / 2 + QStab.T ρ v y ^ p / 2 by ring] at h
    have hmink := E_minkowski_rpow hr1
      (U := fun y => QStab.T ρ u y ^ p / 2) (V := fun y => QStab.T ρ v y ^ p / 2)
      (fun y => div_nonneg (Real.rpow_nonneg (hTu_nn y) _) (by norm_num))
      (fun y => div_nonneg (Real.rpow_nonneg (hTv_nn y) _) (by norm_num))
    have hU_term : QStab.E (fun y => (QStab.T ρ u y ^ p / 2) ^ r) ^ (1 / r) =
        QStab.E (fun y => QStab.T ρ u y ^ q) ^ (p / q) / 2 := by
      have hrew : (fun y => (QStab.T ρ u y ^ p / 2) ^ r) =
          fun y => (2 ^ r)⁻¹ * QStab.T ρ u y ^ q := funext fun y => by
        rw [Real.div_rpow (Real.rpow_nonneg (hTu_nn y) _) (by norm_num),
            ← Real.rpow_mul (hTu_nn y), mul_div_cancel₀ q hp0.ne', div_eq_inv_mul]
      rw [hrew, QStab.E_smul,
          Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
            (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTu_nn y) _),
          Real.inv_rpow (Real.rpow_nonneg (by norm_num) _),
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr0.ne', Real.rpow_one,
          show 1 / r = p / q by simp only [r]; field_simp [hp0.ne', hq0.ne'],
          inv_mul_eq_div]
    have hV_term : QStab.E (fun y => (QStab.T ρ v y ^ p / 2) ^ r) ^ (1 / r) =
        QStab.E (fun y => QStab.T ρ v y ^ q) ^ (p / q) / 2 := by
      have hrew : (fun y => (QStab.T ρ v y ^ p / 2) ^ r) =
          fun y => (2 ^ r)⁻¹ * QStab.T ρ v y ^ q := funext fun y => by
        rw [Real.div_rpow (Real.rpow_nonneg (hTv_nn y) _) (by norm_num),
            ← Real.rpow_mul (hTv_nn y), mul_div_cancel₀ q hp0.ne', div_eq_inv_mul]
      rw [hrew, QStab.E_smul,
          Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
            (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTv_nn y) _),
          Real.inv_rpow (Real.rpow_nonneg (by norm_num) _),
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr0.ne', Real.rpow_one,
          show 1 / r = p / q by simp only [r]; field_simp [hp0.ne', hq0.ne'],
          inv_mul_eq_div]
    -- Apply induction hypothesis to `u` and `v` (raised to power `p`).
    have hIH_u : QStab.E (fun y => QStab.T ρ u y ^ q) ^ (p / q) ≤ QStab.E (fun y => u y ^ p) := by
      have h1 := ih u hu_nn
      have hnn := QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTu_nn y) q
      have hnn' := QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hu_nn y) p
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hp0.le
      rwa [← Real.rpow_mul hnn, one_div_mul_eq_div,
           ← Real.rpow_mul hnn', one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    have hIH_v : QStab.E (fun y => QStab.T ρ v y ^ q) ^ (p / q) ≤ QStab.E (fun y => v y ^ p) := by
      have h1 := ih v hv_nn
      have hnn := QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTv_nn y) q
      have hnn' := QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hv_nn y) p
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hp0.le
      rwa [← Real.rpow_mul hnn, one_div_mul_eq_div,
           ← Real.rpow_mul hnn', one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    have hEf_nn : 0 ≤ QStab.E (fun x => QStab.T ρ f x ^ q) :=
      QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (T_nonneg hρ0.le hρ1 hf x) _
    have hstep : QStab.E (fun x => QStab.T ρ f x ^ q) ^ (p / q) ≤ QStab.E (fun x => f x ^ p) := by
      calc QStab.E (fun x => QStab.T ρ f x ^ q) ^ (p / q)
          = QStab.E (fun x => QStab.T ρ f x ^ q) ^ (1 / r) := by
            congr 1; simp only [r]; field_simp [hp0.ne', hq0.ne']
        _ ≤ QStab.E (fun y => ((QStab.T ρ u y ^ p / 2) + (QStab.T ρ v y ^ p / 2)) ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow hEf_nn hE_q (by positivity)
        _ ≤ QStab.E (fun y => QStab.T ρ u y ^ q) ^ (p / q) / 2 +
            QStab.E (fun y => QStab.T ρ v y ^ q) ^ (p / q) / 2 := by
            rw [← hU_term, ← hV_term]; exact hmink
        _ ≤ QStab.E (fun y => u y ^ p) / 2 + QStab.E (fun y => v y ^ p) / 2 := by linarith
        _ = QStab.E (fun x => f x ^ p) := by rw [QStab.HC.E_option]; ring
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hEf_nn _) hstep (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul hEf_nn, show p / q * (1 / p) = 1 / q by field_simp [hp0.ne', hq0.ne']] at hfinal

/-- **Forward Indicator Bonami–Beckner Hypercontractivity**:
For any `{0, 1}`-valued indicator `A : (Fin N → Bool) → ℝ` with `E[A] = δ`, any integer `k ≥ 2`,
and any `ρ ∈ (0, 1]`:
  `E[(T_ρ A)^k] ≤ δ^{k / (1 + (k - 1) ρ²)}`. -/
theorem bonami_beckner_indicator {N : ℕ} {A : (Fin N → Bool) → ℝ}
    (hA : ∀ x, A x = 0 ∨ A x = 1) {k : ℕ} (hk : 2 ≤ k)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    QStab.E (fun x => QStab.T ρ A x ^ k) ≤
      QStab.E A ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * ρ ^ 2)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq : (1 : ℝ) < (k : ℝ) := by linarith
  set p : ℝ := 1 + ((k : ℝ) - 1) * ρ ^ 2
  have hp : 1 < p := by
    have : 0 < ((k : ℝ) - 1) * ρ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hρ0)
    simp only [p]; linarith
  have hpq : p ≤ (k : ℝ) := by
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
    simp only [p]; nlinarith
  have hrel : ρ ^ 2 = (p - 1) / ((k : ℝ) - 1) := by
    simp only [p]; field_simp [(by linarith : (k : ℝ) - 1 ≠ 0)]; ring
  have hAnn : ∀ x, 0 ≤ A x := fun x => by
    rcases hA x with h | h
    · rw [h]
    · rw [h]; norm_num
  have hAp : (fun x => A x ^ p) = A := funext fun x => by
    rcases hA x with h | h
    · rw [h, Real.zero_rpow (by linarith)]
    · rw [h, Real.one_rpow]
  have hbb := bonami_beckner_nonneg hp hpq hρ0 hρ1 hrel (Fin N) A hAnn
  rw [hAp] at hbb
  have hTk : (fun x => QStab.T ρ A x ^ (k : ℝ)) = fun x => QStab.T ρ A x ^ k :=
    funext fun x => Real.rpow_natCast _ k
  rw [hTk] at hbb
  have hE_nn : 0 ≤ QStab.E (fun x => QStab.T ρ A x ^ k) :=
    QStab.HC.E_nonneg_of fun x => pow_nonneg (T_nonneg hρ0.le hρ1 hAnn x) k
  have hEA_nn : 0 ≤ QStab.E A := QStab.HC.E_nonneg_of hAnn
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hE_nn _) hbb (by linarith : (0 : ℝ) ≤ (k : ℝ))
  rw [← Real.rpow_mul hE_nn, one_div_mul_cancel (by linarith : (k : ℝ) ≠ 0), Real.rpow_one,
      ← Real.rpow_mul hEA_nn, one_div_mul_eq_div] at hpow
  exact hpow

end YuQ9.Exterior


