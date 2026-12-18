-- Prove2me | Definitions.hex_39.hex_16.Def_YuQ9_Tails_LowBetaAux
-- name    : YuQ9_Tails_LowBetaAux
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:44:26.216176+00:00
-- url     : https://prove2.me/theorems/39168bbb-5989-59a8-8b5d-756dac21674e
-- title:
--   YuQ9.Tails.LowBetaAux: verbatim lift of upstream YuQ9/Tails/LowBetaAux.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Tails/LowBetaAux.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 12 public constants, 11 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1321-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_1f.hex_13.Def_YuQ9_Tails_Gaussian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.LowBetaAux`: Analytic Auxiliary Lemmas for `exp_y` and `erf_lin` (Section 5.6)

Modular analytic building blocks for `YuQ9.Tails.LowBeta` (Proposition 5.6 of
`refs/yu_q9_end_to_end_proof.tex`):

1. **Log-cosine fourth-order bound** (`neg_log_cos_sub_half_sq_le`): for `0 < u₀ < π/2`,
   `c₀ = (-log(cos u₀) - u₀²/2) / u₀⁴ > 0`, and `|u| ≤ u₀`:
   `-log(cos u) - u²/2 ≤ c₀ u⁴`, proved via elementary calculus (`r'''(x) = x sin x ≥ 0`).
2. **Unimodality** (`unimodal_v_div_pow52`): `v ↦ v / ((1 + 2 g v)² √(1 + 2 g v))` peaks at
   `1 / (3 g)`.
3. **Finite-cube `L²` Minkowski integral inequality** (`sqrt_E_integral_sq_le`).
4. **Frullani's Gaussian integral** (`frullani_gaussian`) and high-frequency exponential tail
   (`integral_Ioi_exp_neg_div_w_le`).
5. **Complex noise-operator product norm bound** (`E_T_sin_sub_sq_le`) for
   `‖T_r[sin(w Y)] - e^{-ω v w² / 2} sin(r w Y)‖₂²`.
6. **Finite Taylor bounds for `cos` up to degree 8** and the exact **one-sided `u⁶` remainder
   bounds** `R_A(u) ≤ K_A u⁶` and `-R_B(u) ≤ K_B u⁶` (`remainder_A_le`, `neg_remainder_B_le`)
   matching `closed_form_u6_consts_arb` in `exact_q9.py`.
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter Finset QStab QStab.HC
open scoped Topology

/-! ## 1. Log-Cosine Fourth-Order Bound and Unimodality (for `exp_y`) -/

/-- Elementary monotonicity: `u ↦ (-log(cos u) - u²/2) / u⁴` is nondecreasing on `(0, π/2)` and
positive, hence `-log(cos u) - u²/2 ≤ c₀ u⁴` on `[-u₀, u₀]` for any `0 < u₀ < π/2`. -/
theorem neg_log_cos_sub_half_sq_le {u₀ : ℝ} (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < Real.pi / 2) :
    let c₀ := (-Real.log (Real.cos u₀) - u₀ ^ 2 / 2) / u₀ ^ 4
    0 < c₀ ∧ ∀ u : ℝ, |u| ≤ u₀ → -Real.log (Real.cos u) - u ^ 2 / 2 ≤ c₀ * u ^ 4 := by
  intro c₀
  -- Step A: `r(x) = x (2 + cos x) - 3 sin x ≥ 0` on `[0, π]`.
  let r : ℝ → ℝ := fun x => x * (2 + Real.cos x) - 3 * Real.sin x
  let r' : ℝ → ℝ := fun x => 2 - 2 * Real.cos x - x * Real.sin x
  let r'' : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hr_deriv : ∀ x, HasDerivAt r (r' x) x := fun x => by
    dsimp [r, r']
    have h1 := (hasDerivAt_id x).mul ((hasDerivAt_const x (2 : ℝ)).add (Real.hasDerivAt_cos x))
    have h2 := (Real.hasDerivAt_sin x).const_mul 3
    exact (h1.sub h2).congr_deriv (by dsimp only [Pi.add_apply, id_eq]; ring)
  have hr'_deriv : ∀ x, HasDerivAt r' (r'' x) x := fun x => by
    dsimp [r', r'']
    have h1 := (hasDerivAt_const x (2 : ℝ)).sub ((Real.hasDerivAt_cos x).const_mul 2)
    have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_sin x)
    exact (h1.sub h2).congr_deriv (by dsimp only [id_eq]; ring)
  have hr''_deriv : ∀ x, HasDerivAt r'' (x * Real.sin x) x := fun x => by
    dsimp [r'']
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    exact (h1.sub h2).congr_deriv (by dsimp only [id_eq]; ring)
  have hr''_nn : ∀ x ∈ Icc (0 : ℝ) Real.pi, 0 ≤ r'' x := by
    have hmono : MonotoneOn r'' (Icc (0 : ℝ) Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (continuous_iff_continuousAt.mpr fun x => (hr''_deriv x).continuousAt).continuousOn
        (fun x _ => (hr''_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; rw [(hr''_deriv x).deriv]
          exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le))
    intro x hx
    have h0 : r'' 0 = 0 := by simp [r'']
    rw [← h0]; exact hmono ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  have hr'_nn : ∀ x ∈ Icc (0 : ℝ) Real.pi, 0 ≤ r' x := by
    have hmono : MonotoneOn r' (Icc (0 : ℝ) Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (continuous_iff_continuousAt.mpr fun x => (hr'_deriv x).continuousAt).continuousOn
        (fun x _ => (hr'_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; rw [(hr'_deriv x).deriv]
          exact hr''_nn x ⟨hx.1.le, hx.2.le⟩)
    intro x hx
    have h0 : r' 0 = 0 := by simp [r']
    rw [← h0]; exact hmono ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  have hr_nn : ∀ x ∈ Icc (0 : ℝ) Real.pi, 0 ≤ r x := by
    have hmono : MonotoneOn r (Icc (0 : ℝ) Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (continuous_iff_continuousAt.mpr fun x => (hr_deriv x).continuousAt).continuousOn
        (fun x _ => (hr_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; rw [(hr_deriv x).deriv]
          exact hr'_nn x ⟨hx.1.le, hx.2.le⟩)
    intro x hx
    have h0 : r 0 = 0 := by simp [r]
    rw [← h0]; exact hmono ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  -- Step B: `q(u) = u * (sin u / cos u) + 4 * log(cos u) + u² ≥ 0` on `[0, u₀]`.
  let q : ℝ → ℝ := fun u => u * (Real.sin u / Real.cos u) + 4 * Real.log (Real.cos u) + u ^ 2
  have hcos_pos : ∀ u ∈ Icc (0 : ℝ) u₀, 0 < Real.cos u := fun u hu =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_lt hu.2 hu₀_lt⟩
  have hq_deriv : ∀ u ∈ Icc (0 : ℝ) u₀, HasDerivAt q (r (2 * u) / (2 * Real.cos u ^ 2)) u := by
    intro u hu
    have hcpos : 0 < Real.cos u := hcos_pos u hu
    have hcne : Real.cos u ≠ 0 := hcpos.ne'
    have htan : HasDerivAt (fun t : ℝ => Real.sin t / Real.cos t) (1 / Real.cos u ^ 2) u := by
      have h := (Real.hasDerivAt_sin u).div (Real.hasDerivAt_cos u) hcne
      refine h.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq u
      field_simp [hcne]; nlinarith
    have h1 := (hasDerivAt_id u).mul htan
    have h2 := ((Real.hasDerivAt_cos u).log hcne).const_mul 4
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    refine ((h1.add h2).add h3).congr_deriv ?_
    dsimp [r]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    field_simp [hcne]; ring
  have hq_nn : ∀ u ∈ Icc (0 : ℝ) u₀, 0 ≤ q u := by
    have hmono : MonotoneOn q (Icc (0 : ℝ) u₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u₀)
        (fun u hu => (hq_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          exact (hq_deriv u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hq_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
          exact div_nonneg (hr_nn (2 * u) ⟨by linarith [hu.1], by linarith [hu.2, hu₀_lt]⟩) (by positivity))
    intro u hu
    have h0 : q 0 = 0 := by simp [q]
    rw [← h0]; exact hmono ⟨le_rfl, hu₀_pos.le⟩ hu hu.1
  -- Step C: `g(u) = (-log(cos u) - u²/2) / u⁴` is nondecreasing on `(0, u₀]`.
  let f : ℝ → ℝ := fun u => -Real.log (Real.cos u) - u ^ 2 / 2
  have hf_deriv : ∀ u ∈ Icc (0 : ℝ) u₀, HasDerivAt f (Real.sin u / Real.cos u - u) u := by
    intro u hu
    have hcne : Real.cos u ≠ 0 := (hcos_pos u hu).ne'
    have h1 := ((Real.hasDerivAt_cos u).log hcne).neg
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u :=
      ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by ring)
  -- Also `f(u₀) > 0` (since `f'(u) = (sin u - u cos u) / cos u = r''(u) / cos u > 0` on `(0, u₀]`).
  have hf_pos : 0 < f u₀ := by
    have h0 : f 0 = 0 := by simp [f]
    -- Use MVT on `[0, u₀]`: `f(u₀) - f(0) = f'(ξ) * u₀` with `ξ ∈ (0, u₀)`.
    have hmvt := exists_hasDerivAt_eq_slope f (fun u => Real.sin u / Real.cos u - u) hu₀_pos
      (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => hf_deriv u ⟨hu.1.le, hu.2.le⟩)
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    have hξ_pos : 0 < ξ := hξ.1
    have hξ_lt : ξ < Real.pi / 2 := hξ.2.trans hu₀_lt
    -- `r''(ξ) > 0` since `r'''(x) = x sin x > 0` on `(0, ξ]`.
    have hr''_pos : 0 < r'' ξ := by
      have hm2 := exists_hasDerivAt_eq_slope r'' (fun x => x * Real.sin x) hξ_pos
        (continuous_iff_continuousAt.mpr fun x => (hr''_deriv x).continuousAt).continuousOn
        (fun x _ => hr''_deriv x)
      obtain ⟨η, hη, hη_eq⟩ := hm2
      have h0' : r'' 0 = 0 := by simp [r'']
      rw [h0', sub_zero, sub_zero] at hη_eq
      have hsin_pos : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη.1 (by linarith [hη.2, hξ_lt, Real.pi_pos])
      have hprod_pos : 0 < η * Real.sin η := mul_pos hη.1 hsin_pos
      have hr_eq : r'' ξ = η * Real.sin η * ξ := ((eq_div_iff hξ_pos.ne').mp hη_eq).symm
      rw [hr_eq]; exact mul_pos hprod_pos hξ_pos
    have hderiv_pos : 0 < Real.sin ξ / Real.cos ξ - ξ := by
      have hcpos := hcos_pos ξ ⟨hξ.1.le, hξ.2.le⟩
      have heq : Real.sin ξ / Real.cos ξ - ξ = r'' ξ / Real.cos ξ := by
        dsimp [r'']; field_simp [hcpos.ne']
      rw [heq]; exact div_pos hr''_pos hcpos
    rw [h0, sub_zero, sub_zero] at hslope
    have hf_eq : f u₀ = (Real.sin ξ / Real.cos ξ - ξ) * u₀ := ((eq_div_iff hu₀_pos.ne').mp hslope).symm
    rw [hf_eq]; exact mul_pos hderiv_pos hu₀_pos
  have hc₀_pos : 0 < c₀ := div_pos hf_pos (pow_pos hu₀_pos 4)
  refine ⟨hc₀_pos, ?_⟩
  intro u hu
  suffices hnn : ∀ t : ℝ, 0 ≤ t → t ≤ u₀ → f t ≤ c₀ * t ^ 4 by
    rcases le_total 0 u with h | h
    · exact hnn u h (by rwa [abs_of_nonneg h] at hu)
    · have h1 := hnn (-u) (by linarith) (by rwa [abs_of_nonpos h] at hu)
      dsimp [f] at h1 ⊢
      rw [Real.cos_neg, neg_sq] at h1
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [h4] at h1
  intro t ht0 htu₀
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [f]
  · -- Show `g(x) = f(x) / x^4` is monotone on `[t, u₀]`.
    let g : ℝ → ℝ := fun x => f x / x ^ 4
    have hg_deriv : ∀ x ∈ Icc t u₀, HasDerivAt g (q x / x ^ 5) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ht_pos hx.1
      have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx_pos.ne'
      have hpow : HasDerivAt (fun z : ℝ => z ^ 4) (4 * x ^ 3) x := by
        simpa using hasDerivAt_pow 4 x
      have hdiv := (hf_deriv x ⟨hx_pos.le, hx.2⟩).div hpow hx4
      refine hdiv.congr_deriv ?_
      dsimp [q, f]
      field_simp [hx_pos.ne']; ring
    have hg_mono : MonotoneOn g (Icc t u₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t u₀)
        (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hg_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
          have hx_pos : 0 < x := lt_of_lt_of_le ht_pos hx.1.le
          exact div_nonneg (hq_nn x ⟨hx_pos.le, hx.2.le⟩) (pow_nonneg hx_pos.le 5))
    have hgle : g t ≤ g u₀ := hg_mono ⟨le_rfl, htu₀⟩ ⟨htu₀, le_rfl⟩ htu₀
    have hgu0 : g u₀ = c₀ := rfl
    rw [hgu0] at hgle
    exact (div_le_iff₀ (pow_pos ht_pos 4)).mp hgle

/-- Unimodality of `h(v) = v / ((1 + 2 g v)² √(1 + 2 g v))` on `[0, ∞)` (peaks at `v = 1 / (3 g)`). -/
theorem unimodal_v_div_pow52 {g V_lo V_hi v : ℝ}
    (hg : 0 < g) (hVlo : 0 ≤ V_lo) (hvlo : V_lo ≤ v) (hvhi : v ≤ V_hi) :
    let h : ℝ → ℝ := fun x => x / ((1 + 2 * g * x) ^ 2 * Real.sqrt (1 + 2 * g * x))
    let v_pk : ℝ := min V_hi (max V_lo (1 / (3 * g)))
    h v ≤ h v_pk := by
  intro h v_pk
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt h ((1 - 3 * g * x) / ((1 + 2 * g * x) ^ 3 * Real.sqrt (1 + 2 * g * x))) x := by
    intro x hx
    have hpos : 0 < 1 + 2 * g * x := by nlinarith [hx.out]
    have hsq_pos : 0 < Real.sqrt (1 + 2 * g * x) := Real.sqrt_pos.mpr hpos
    have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * g * t) (2 * g) x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 * g))).congr_deriv (by ring)
    have hsq2 : HasDerivAt (fun t : ℝ => (1 + 2 * g * t) ^ 2) (2 * (1 + 2 * g * x) * (2 * g)) x := by
      have h1 := (hasDerivAt_pow 2 (1 + 2 * g * x)).comp x hlin
      exact h1.congr_deriv (by norm_num)
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + 2 * g * t))
        (2 * g / (2 * Real.sqrt (1 + 2 * g * x))) x := by
      have h1 := (Real.hasDerivAt_sqrt hpos.ne').comp x hlin
      exact h1.congr_deriv (by ring)
    have hden := hsq2.mul hsqrt
    have hden_ne : (1 + 2 * g * x) ^ 2 * Real.sqrt (1 + 2 * g * x) ≠ 0 := by positivity
    have hq := (hasDerivAt_id x).div hden hden_ne
    refine hq.congr_deriv ?_
    dsimp only [Pi.mul_apply, id_eq]
    have hsq_id : Real.sqrt (1 + 2 * g * x) ^ 2 = 1 + 2 * g * x := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', hsq_pos.ne']
    nlinarith [hsq_id]
  have hmono : MonotoneOn h (Icc (0 : ℝ) (1 / (3 * g))) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / (3 * g)))
      (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x hx.1.le).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv x hx.1.le).deriv]
        have hpos : 0 < 1 + 2 * g * x := by nlinarith [hx.1]
        have hnum : 0 ≤ 1 - 3 * g * x := by
          have := (le_div_iff₀ (by positivity : 0 < 3 * g)).mp hx.2.le; linarith
        exact div_nonneg hnum (by positivity))
  have hpeak_pos : (0 : ℝ) ≤ 1 / (3 * g) := by positivity
  have hanti : AntitoneOn h (Ici (1 / (3 * g))) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (1 / (3 * g)))
      (fun x hx => (hderiv x (hpeak_pos.trans hx)).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        exact (hderiv x (hpeak_pos.trans hx.le)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hderiv x (hpeak_pos.trans hx.le)).deriv]
        have hx0 : 0 ≤ x := hpeak_pos.trans hx.le
        have hpos : 0 < 1 + 2 * g * x := by nlinarith
        have hnum : 1 - 3 * g * x ≤ 0 := by
          have := (div_le_iff₀ (by positivity : 0 < 3 * g)).mp hx.le; linarith
        exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity))
  have hv0 : 0 ≤ v := hVlo.trans hvlo
  rcases le_total v (1 / (3 * g)) with hle | hge
  · -- `v ≤ 1/(3g)`: `v ≤ v_pk ≤ 1/(3g)`.
    have hv_le_pk : v ≤ v_pk := by
      dsimp [v_pk]; exact le_min hvhi (le_max_of_le_right hle)
    have hpk_le : v_pk ≤ 1 / (3 * g) := by
      dsimp [v_pk]
      have : max V_lo (1 / (3 * g)) = 1 / (3 * g) := max_eq_right (hvlo.trans hle)
      rw [this]; exact min_le_right _ _
    exact hmono ⟨hv0, hle⟩ ⟨hv0.trans hv_le_pk, hpk_le⟩ hv_le_pk
  · -- `1/(3g) ≤ v`: `1/(3g) ≤ v_pk ≤ v`.
    have hpk_le_v : v_pk ≤ v := by
      dsimp [v_pk]
      have h1 : max V_lo (1 / (3 * g)) ≤ v := max_le hvlo hge
      exact (min_le_right _ _).trans h1
    have hpeak_le_pk : 1 / (3 * g) ≤ v_pk := by
      dsimp [v_pk]; exact le_min (hge.trans hvhi) (le_max_right _ _)
    exact hanti hpeak_le_pk hge hpk_le_v

/-! ## 2. Finite-Cube `L²` Minkowski Integral Inequality -/

/-- **Finite-cube `L²` Minkowski integral inequality:**
`√(E[(∫_{w ∈ S} F(w, ·))²]) ≤ ∫_{w ∈ S} √(E[F(w, ·)²])`. -/
theorem sqrt_E_integral_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ℝ} {F : ℝ → (ι → Bool) → ℝ}
    (hF_int : ∀ x, IntegrableOn (fun w => F w x) S volume)
    (hN_int : IntegrableOn (fun w => Real.sqrt (E (fun x => F w x ^ 2))) S volume) :
    Real.sqrt (E (fun x => (∫ w in S, F w x) ^ 2)) ≤
      ∫ w in S, Real.sqrt (E (fun x => F w x ^ 2)) := by
  set h : (ι → Bool) → ℝ := fun x => ∫ w in S, F w x
  set N : ℝ := Real.sqrt (E (fun x => h x ^ 2))
  have hEh_nn : 0 ≤ E (fun x => h x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
  · rw [← hN0]
    exact setIntegral_nonneg_of_ae (Eventually.of_forall fun w => Real.sqrt_nonneg _)
  · -- `N² = E[h²] = ∫_{w ∈ S} E[h · F(w)] ≤ ∫_{w ∈ S} N · √(E[F(w)²]) = N · ∫_{w ∈ S} √(E[F(w)²])`.
    have hN2 : N ^ 2 = ∫ w in S, E (fun x => h x * F w x) := by
      rw [Real.sq_sqrt hEh_nn]
      have h1 : ∀ x : ι → Bool, h x ^ 2 = ∫ w in S, h x * F w x := fun x => by
        rw [sq, integral_const_mul]
      simp_rw [h1]
      unfold E
      rw [← integral_finsetSum _ fun x _ => (hF_int x).const_mul (h x), ← integral_div]
    have hE_int : IntegrableOn (fun w => E (fun x => h x * F w x)) S volume := by
      unfold E
      exact (integrable_finsetSum Finset.univ fun x _ => (hF_int x).const_mul (h x)).div_const _
    have hle : ∫ w in S, E (fun x => h x * F w x) ≤
        ∫ w in S, N * Real.sqrt (E (fun x => F w x ^ 2)) := by
      refine integral_mono hE_int (hN_int.const_mul N) fun w => ?_
      have hcs := E_mul_sq_le h (F w)
      have hFw_nn : 0 ≤ E (fun x => F w x ^ 2) := E_nonneg_of fun x => sq_nonneg _
      have hsq : E (fun x => h x * F w x) ^ 2 ≤ (N * Real.sqrt (E (fun x => F w x ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hEh_nn, Real.sq_sqrt hFw_nn]; exact hcs
      have hrhs_nn : 0 ≤ N * Real.sqrt (E (fun x => F w x ^ 2)) := mul_nonneg hN_nn (Real.sqrt_nonneg _)
      nlinarith
    rw [integral_const_mul] at hle
    rw [← hN2] at hle
    nlinarith

/-! ## 3. Frullani's Gaussian Integral and High-Frequency Tail -/

/-- Exact exponential integral `∫_{w > Ω} w exp(-A w²) dw = exp(-A Ω²) / (2 A)` for `A > 0`. -/
lemma setIntegral_Ioi_mul_exp_neg_sq {A : ℝ} (hA : 0 < A) (Ω : ℝ) :
    ∫ w in Ioi Ω, w * Real.exp (-A * w ^ 2) = Real.exp (-A * Ω ^ 2) / (2 * A) := by
  let F : ℝ → ℝ := fun w => -Real.exp (-A * w ^ 2) / (2 * A)
  have hF' : ∀ w ∈ Ici Ω, HasDerivAt F (w * Real.exp (-A * w ^ 2)) w := fun w _ => by
    dsimp [F]
    have hsq : HasDerivAt (fun t : ℝ => -A * t ^ 2) (-2 * A * w) w :=
      ((hasDerivAt_pow 2 w).const_mul (-A)).congr_deriv (by simp; ring)
    have hexp := (Real.hasDerivAt_exp (-A * w ^ 2)).comp w hsq
    refine (hexp.neg.div_const (2 * A)).congr_deriv ?_
    field_simp [hA.ne']
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_mul_sq_atTop 0 hA).const_mul (-(1 / (2 * A)))
    simp only [mul_zero] at h0
    refine h0.congr fun w => ?_
    dsimp [F]; rw [pow_zero, one_mul]; ring
  have hint : IntegrableOn (fun w : ℝ => w * Real.exp (-A * w ^ 2)) (Ioi Ω) volume :=
    ((integrable_pow_mul_exp_neg_mul_sq 1 hA).congr (Eventually.of_forall fun w => by
      dsimp only; rw [pow_one])).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hF' hint hF_top
  rw [h]; dsimp [F]; ring

/-- High-frequency tail bound: for `A > 0` and `Ω > 0`,
`∫_{w > Ω} (exp(-A w²) / w) dw ≤ exp(-A Ω²) / (2 A Ω²)`. -/
theorem integral_Ioi_exp_neg_div_w_le {A Ω : ℝ} (hA : 0 < A) (hΩ : 0 < Ω) :
    ∫ w in Ioi Ω, Real.exp (-A * w ^ 2) / w ≤ Real.exp (-A * Ω ^ 2) / (2 * A * Ω ^ 2) := by
  have hint_lhs : IntegrableOn (fun w : ℝ => Real.exp (-A * w ^ 2) / w) (Ioi Ω) volume := by
    refine ((integrable_exp_neg_mul_sq hA).const_mul (1 / Ω)).integrableOn.mono'
      (ContinuousOn.aestronglyMeasurable (by
        intro w hw; exact ((Continuous.continuousAt (by fun_prop)).div continuousAt_id
          (ne_of_gt (lt_trans hΩ hw))).continuousWithinAt) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
    have hw_pos : 0 < w := lt_trans hΩ hw
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hw_pos), one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hΩ hw.out.le) (Real.exp_pos _).le
  have hint_rhs : IntegrableOn (fun w : ℝ => (1 / Ω ^ 2) * (w * Real.exp (-A * w ^ 2))) (Ioi Ω) volume :=
    (((integrable_pow_mul_exp_neg_mul_sq 1 hA).congr (Eventually.of_forall fun w => by
      dsimp only; rw [pow_one])).const_mul (1 / Ω ^ 2)).integrableOn
  calc ∫ w in Ioi Ω, Real.exp (-A * w ^ 2) / w
      ≤ ∫ w in Ioi Ω, (1 / Ω ^ 2) * (w * Real.exp (-A * w ^ 2)) := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun w hw => ?_
        have hw_pos : 0 < w := lt_trans hΩ hw
        have hinv : 1 / w ≤ w / Ω ^ 2 := by
          rw [div_le_div_iff₀ hw_pos (sq_pos_of_pos hΩ)]
          nlinarith [hw.out]
        have hmul := mul_le_mul_of_nonneg_right hinv (Real.exp_pos (-A * w ^ 2)).le
        linarith [show (1 / w) * Real.exp (-A * w ^ 2) = Real.exp (-A * w ^ 2) / w by ring,
          show (w / Ω ^ 2) * Real.exp (-A * w ^ 2) = (1 / Ω ^ 2) * (w * Real.exp (-A * w ^ 2)) by ring]
    _ = (1 / Ω ^ 2) * ∫ w in Ioi Ω, w * Real.exp (-A * w ^ 2) := integral_const_mul _ _
    _ = (1 / Ω ^ 2) * (Real.exp (-A * Ω ^ 2) / (2 * A)) := by rw [setIntegral_Ioi_mul_exp_neg_sq hA Ω]
    _ = Real.exp (-A * Ω ^ 2) / (2 * A * Ω ^ 2) := by ring

/-- Integrability of `(exp(-p w²) - exp(-q w²)) / w` on `(0, ∞)` for `p, q > 0`. -/
lemma integrableOn_frullani_gaussian {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun w : ℝ => (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w) (Ioi (0 : ℝ)) volume := by
  have hsplit : Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · -- On `(0, 1]`, bounded by `|p - q|`.
    have hcont : ContinuousOn (fun w : ℝ => (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w) (Ioc 0 1) := by
      intro w hw
      exact (((Continuous.continuousAt (by fun_prop)).div continuousAt_id (ne_of_gt hw.1))).continuousWithinAt
    refine (integrableOn_const (C := |p - q|) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw => ?_))
    have hw_pos : 0 < w := hw.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    -- By MVT on `t ↦ exp(-t)` between `min (p w²) (q w²)` and `max (p w²) (q w²)`:
    have hexp_lip : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
      intro a b ha hb
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hab)
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => Real.exp (-t))
          (fun t => -Real.exp (-t)) hlt
          (Continuous.continuousOn (by fun_prop))
          (fun t _ => ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring))
        have hdiff : Real.exp (-b) - Real.exp (-a) = -Real.exp (-ξ) * (b - a) := by
          have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope; linarith
        rw [abs_sub_comm, hdiff, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_sub_comm]
        have hle1 : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
        exact mul_le_of_le_one_left (abs_nonneg _) hle1
    have h1 := hexp_lip (p * w ^ 2) (q * w ^ 2) (by positivity) (by positivity)
    have hrew1 : -(p * w ^ 2) = -p * w ^ 2 := by ring
    have hrew2 : -(q * w ^ 2) = -q * w ^ 2 := by ring
    rw [hrew1, hrew2] at h1
    have h2 : |p * w ^ 2 - q * w ^ 2| = |p - q| * w ^ 2 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg w)]
    rw [h2] at h1
    have hw2 : w ^ 2 ≤ w := by nlinarith [hw.1, hw.2]
    exact h1.trans (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
  · -- On `(1, ∞)`, bounded by `exp(-p w²) + exp(-q w²)`.
    have hcont : ContinuousOn (fun w : ℝ => (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w) (Ioi 1) := by
      intro w hw
      exact (((Continuous.continuousAt (by fun_prop)).div continuousAt_id
        (ne_of_gt (lt_trans zero_lt_one hw)))).continuousWithinAt
    refine ((integrable_exp_neg_mul_sq hp).add (integrable_exp_neg_mul_sq hq)).integrableOn.mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
    have hw1 : 1 < w := hw
    have hw_pos : 0 < w := lt_trans zero_lt_one hw1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hw_pos]
    dsimp only [Pi.add_apply]
    calc |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w
        ≤ |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hw1.le
      _ = |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| := div_one _
      _ ≤ |Real.exp (-p * w ^ 2)| + |Real.exp (-q * w ^ 2)| := abs_sub _ _
      _ = Real.exp (-p * w ^ 2) + Real.exp (-q * w ^ 2) := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]

/-- **Frullani's Gaussian Integral:**
For `p, q > 0`, `∫_{w > 0} (|exp(-p w²) - exp(-q w²)| / w) dw = (1 / 2) * |log(q / p)|`. -/
theorem frullani_gaussian {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ w in Ioi (0 : ℝ), |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w =
      (1 / 2) * |Real.log (q / p)| := by
  -- Reduce to `p ≤ q` by symmetry.
  wlog hpq : p ≤ q generalizing p q
  · have h := this hq hp (le_of_not_ge hpq)
    have hlog : |Real.log (p / q)| = |Real.log (q / p)| := by
      rw [← inv_div q p, Real.log_inv, abs_neg]
    rw [hlog] at h
    convert h using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by rw [abs_sub_comm]
  -- Now `0 < p ≤ q`, so `|exp(-p w²) - exp(-q w²)| = exp(-p w²) - exp(-q w²)`.
  have hpos_int : ∫ w in Ioi (0 : ℝ), |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w =
      ∫ w in Ioi (0 : ℝ), (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w])))]
  rw [hpos_int, abs_of_nonneg (Real.log_nonneg ((one_le_div hp).mpr hpq))]
  -- Define `J(b) = ∫_{w > 0} (exp(-p w²) - exp(-b w²)) / w` and differentiate in `b > 0`.
  let J : ℝ → ℝ := fun b => ∫ w in Ioi (0 : ℝ), (Real.exp (-p * w ^ 2) - Real.exp (-b * w ^ 2)) / w
  have hJ' : ∀ b > 0, HasDerivAt J (1 / (2 * b)) b := by
    intro b hb
    let F : ℝ → ℝ → ℝ := fun x w => (Real.exp (-p * w ^ 2) - Real.exp (-x * w ^ 2)) / w
    let F' : ℝ → ℝ → ℝ := fun x w => w * Real.exp (-x * w ^ 2)
    let bound : ℝ → ℝ := fun w => w * Real.exp (-(b / 2) * w ^ 2)
    have hs : Ioi (b / 2) ∈ 𝓝 b := Ioi_mem_nhds (by linarith)
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) volume :=
      ((integrable_pow_mul_exp_neg_mul_sq 1 (by linarith : 0 < b / 2)).congr
        (Eventually.of_forall fun w => by dsimp only [bound]; rw [pow_one])).integrableOn
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') (bound := bound) hs
      (Eventually.of_forall fun x =>
        (ContinuousOn.aestronglyMeasurable (fun w hw =>
          ((Continuous.continuousAt (by fun_prop)).div continuousAt_id (ne_of_gt hw)).continuousWithinAt)
          measurableSet_Ioi))
      (integrableOn_frullani_gaussian hp hb)
      (Continuous.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw x hx => by
        dsimp [F', bound]
        rw [abs_of_pos (mul_pos hw (Real.exp_pos _))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.out, sq_nonneg w])) hw.out.le))
      hbound_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw x _ => by
        dsimp [F, F']
        have hwne : w ≠ 0 := ne_of_gt hw
        have hsq : HasDerivAt (fun t : ℝ => -t * w ^ 2) (-w ^ 2) x :=
          ((hasDerivAt_id x).neg.mul_const (w ^ 2)).congr_deriv (by ring)
        have hexp := (Real.hasDerivAt_exp (-x * w ^ 2)).comp x hsq
        have hnum := (hasDerivAt_const x (Real.exp (-p * w ^ 2))).sub hexp
        refine (hnum.div_const w).congr_deriv ?_
        field_simp [hwne]; ring))
    have heval := setIntegral_Ioi_mul_exp_neg_sq hb 0
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero] at heval
    exact hderiv.2.congr_deriv heval
  -- Compare `J(b)` with `(1/2) log(b / p)` on `[p, q]`.
  let K : ℝ → ℝ := fun b => J b - (1 / 2) * Real.log (b / p)
  have hK' : ∀ b ∈ Icc p q, HasDerivAt K 0 b := by
    intro b hb
    have hb_pos : 0 < b := lt_of_lt_of_le hp hb.1
    have hlog : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log (t / p)) (1 / (2 * b)) b := by
      have h1 : HasDerivAt (fun t : ℝ => t / p) (1 / p) b :=
        ((hasDerivAt_id b).div_const p).congr_deriv (by ring)
      have h2 := (h1.log (div_ne_zero hb_pos.ne' hp.ne')).const_mul (1 / 2 : ℝ)
      refine h2.congr_deriv ?_
      field_simp [hb_pos.ne', hp.ne']
    exact ((hJ' b hb_pos).sub hlog).congr_deriv (by ring)
  have hK_const : K q = K p := by
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope K (fun _ => 0) hlt
        (fun b hb => (hK' b hb).continuousAt.continuousWithinAt)
        (fun b hb => hK' b ⟨hb.1.le, hb.2.le⟩)
      have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
      linarith
  have hKp : K p = 0 := by simp [K, J, div_self hp.ne']
  rw [hKp] at hK_const
  dsimp [K, J] at hK_const
  linarith

/-! ## 4. Complex Noise-Operator Product Norm Bound (for `erf_lin`) -/

/-- Exact complex action of `T_r` on `e^{i w Y}`:
`T_r[cos(w Y)] + i T_r[sin(w Y)] = ∏_j (cos(w a_j) + i r sin(w a_j) sgn(x_j))`. -/
private lemma T_cexp_radSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r w : ℝ) (x : ι → Bool) :
    (T r (fun y => Real.cos (w * radSum a y)) x : ℂ) +
      (T r (fun y => Real.sin (w * radSum a y)) x : ℂ) * Complex.I =
      ∏ j : ι, ((Real.cos (w * a j) : ℂ) + (r * Real.sin (w * a j) * sgn (x j) : ℂ) * Complex.I) := by
  unfold T
  have hker : ∀ y : ι → Bool,
      ((∏ j : ι, kfac r (x j) (y j) : ℝ) : ℂ) *
        ((Real.cos (w * radSum a y) : ℂ) + (Real.sin (w * radSum a y) : ℂ) * Complex.I) =
      ∏ j : ι, ((kfac r (x j) (y j) : ℂ) *
        ((Real.cos (w * a j) : ℂ) + (Real.sin (w * a j) * sgn (y j) : ℂ) * Complex.I)) := by
    intro y
    have hcexp : ((Real.cos (w * radSum a y) : ℂ) + (Real.sin (w * radSum a y) : ℂ) * Complex.I) =
        Complex.exp ((w * radSum a y : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hcexp]
    have hsum_exp : Complex.exp ((w * radSum a y : ℝ) * Complex.I) =
        ∏ j : ι, Complex.exp ((w * a j * sgn (y j) : ℝ) * Complex.I) := by
      unfold radSum
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_exp, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    cases y j <;> simp [sgn]
  have hlhs : ((∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.cos (w * radSum a y) : ℝ) : ℂ) +
      ((∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.sin (w * radSum a y) : ℝ) : ℂ) * Complex.I =
      ∑ y : ι → Bool, ((∏ i, kfac r (x i) (y i) : ℝ) : ℂ) *
        ((Real.cos (w * radSum a y) : ℂ) + (Real.sin (w * radSum a y) : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs]
  simp_rw [hker]
  let g : ι → Bool → ℂ := fun j b =>
    (kfac r (x j) b : ℂ) * ((Real.cos (w * a j) : ℂ) + (Real.sin (w * a j) * sgn b : ℂ) * Complex.I)
  change ∑ y : ι → Bool, ∏ j : ι, g j (y j) = _
  rw [← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  dsimp [g]
  cases x j <;> simp only [kfac, sgn, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat] <;> ring

/-- Exact norm-squared of `T_r[e^{i w Y}](x)` (independent of `x`!):
`T_r[cos(w Y)](x)² + T_r[sin(w Y)](x)² = ∏_j (1 - (1 - r²) sin²(w a_j))`. -/
lemma T_cos_sq_add_T_sin_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r w : ℝ) (x : ι → Bool) :
    T r (fun y => Real.cos (w * radSum a y)) x ^ 2 +
      T r (fun y => Real.sin (w * radSum a y)) x ^ 2 =
      ∏ j : ι, (1 - (1 - r ^ 2) * Real.sin (w * a j) ^ 2) := by
  have h := congrArg Complex.normSq (T_cexp_radSum a r w x)
  have hlhs : Complex.normSq ((T r (fun y => Real.cos (w * radSum a y)) x : ℂ) +
      (T r (fun y => Real.sin (w * radSum a y)) x : ℂ) * Complex.I) =
      T r (fun y => Real.cos (w * radSum a y)) x ^ 2 +
        T r (fun y => Real.sin (w * radSum a y)) x ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  rw [hlhs, map_prod] at h
  rw [h]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
  have hsgn2 : sgn (x j) ^ 2 = 1 := by cases x j <;> simp [sgn]
  have hsc := Real.sin_sq_add_cos_sq (w * a j)
  nlinarith [hsgn2, hsc]

/-- Exact cross-inner-product identity:
`E[T_r[cos(w Y)] cos(r w Y) + T_r[sin(w Y)] sin(r w Y)] = ∏_j (cos(w a_j) cos(r w a_j) + r sin(w a_j) sin(r w a_j))`. -/
lemma E_T_cross_trig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r w : ℝ) :
    E (fun x => T r (fun y => Real.cos (w * radSum a y)) x * Real.cos (r * w * radSum a x) +
                T r (fun y => Real.sin (w * radSum a y)) x * Real.sin (r * w * radSum a x)) =
      ∏ j : ι, (Real.cos (w * a j) * Real.cos (r * w * a j) +
                r * Real.sin (w * a j) * Real.sin (r * w * a j)) := by
  have hpt : ∀ x : ι → Bool,
      ((T r (fun y => Real.cos (w * radSum a y)) x * Real.cos (r * w * radSum a x) +
        T r (fun y => Real.sin (w * radSum a y)) x * Real.sin (r * w * radSum a x) : ℝ)) =
      (∏ j : ι, (((Real.cos (w * a j) * Real.cos (r * w * a j) +
                    r * Real.sin (w * a j) * Real.sin (r * w * a j) : ℝ) : ℂ) +
                  (((r * Real.sin (w * a j) * Real.cos (r * w * a j) -
                    Real.cos (w * a j) * Real.sin (r * w * a j)) * sgn (x j) : ℝ) : ℂ) * Complex.I)).re := by
    intro x
    have h1 := T_cexp_radSum a r w x
    have h2 : ((Real.cos (r * w * radSum a x) : ℂ) - (Real.sin (r * w * radSum a x) : ℂ) * Complex.I) =
        ∏ j : ι, ((Real.cos (r * w * a j) : ℂ) - (Real.sin (r * w * a j) * sgn (x j) : ℂ) * Complex.I) := by
      have hcexp : ((Real.cos (r * w * radSum a x) : ℂ) - (Real.sin (r * w * radSum a x) : ℂ) * Complex.I) =
          Complex.exp ((-(r * w * radSum a x) : ℝ) * Complex.I) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        simp only [Complex.ofReal_neg]; ring
      rw [hcexp]
      have hsum_exp : Complex.exp ((-(r * w * radSum a x) : ℝ) * Complex.I) =
          ∏ j : ι, Complex.exp ((-(r * w * a j * sgn (x j)) : ℝ) * Complex.I) := by
        unfold radSum
        rw [← Complex.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_exp]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      cases x j <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
        neg_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_one] <;> ring
    have hmul := congrArg₂ (· * ·) h1 h2
    rw [← Finset.prod_mul_distrib] at hmul
    have hfac : ∀ j : ι,
        (((Real.cos (w * a j) : ℂ) + (r * Real.sin (w * a j) * sgn (x j) : ℂ) * Complex.I) *
         ((Real.cos (r * w * a j) : ℂ) - (Real.sin (r * w * a j) * sgn (x j) : ℂ) * Complex.I)) =
        (((Real.cos (w * a j) * Real.cos (r * w * a j) +
           r * Real.sin (w * a j) * Real.sin (r * w * a j) : ℝ) : ℂ) +
         (((r * Real.sin (w * a j) * Real.cos (r * w * a j) -
           Real.cos (w * a j) * Real.sin (r * w * a j)) * sgn (x j) : ℝ) : ℂ) * Complex.I) := by
      intro j
      have hsgn2 : (sgn (x j) : ℂ) * (sgn (x j) : ℂ) = 1 := by cases x j <;> simp [sgn]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      calc ((Real.cos (w * a j) : ℂ) + (r : ℂ) * Real.sin (w * a j) * sgn (x j) * Complex.I) *
           ((Real.cos (r * w * a j) : ℂ) - Real.sin (r * w * a j) * sgn (x j) * Complex.I)
          = (Real.cos (w * a j) : ℂ) * Real.cos (r * w * a j) -
            (r : ℂ) * Real.sin (w * a j) * Real.sin (r * w * a j) * ((sgn (x j) : ℂ) * (sgn (x j) : ℂ)) * Complex.I ^ 2 +
            ((r : ℂ) * Real.sin (w * a j) * Real.cos (r * w * a j) -
             Real.cos (w * a j) * Real.sin (r * w * a j)) * sgn (x j) * Complex.I := by ring
        _ = _ := by rw [hsgn2, hI2]; ring
    simp_rw [hfac] at hmul
    have hre := congrArg Complex.re hmul
    rw [← hre]
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
    ring
  simp_rw [hpt]
  unfold E
  rw [← Complex.re_sum]
  let g : ι → Bool → ℂ := fun j b =>
    (((Real.cos (w * a j) * Real.cos (r * w * a j) +
       r * Real.sin (w * a j) * Real.sin (r * w * a j) : ℝ) : ℂ) +
     (((r * Real.sin (w * a j) * Real.cos (r * w * a j) -
       Real.cos (w * a j) * Real.sin (r * w * a j)) * sgn b : ℝ) : ℂ) * Complex.I)
  change (∑ x : ι → Bool, ∏ j : ι, g j (x j)).re / 2 ^ Fintype.card ι = _
  rw [← Fintype.prod_sum g]
  have hcoord : ∀ j : ι,
      ∑ b : Bool, g j b =
      ((2 * (Real.cos (w * a j) * Real.cos (r * w * a j) +
             r * Real.sin (w * a j) * Real.sin (r * w * a j)) : ℝ) : ℂ) := by
    intro j; rw [Fintype.sum_bool]; dsimp [g]
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  simp_rw [hcoord, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]
  have h2ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_div_cancel_left₀ _ h2ne

/-- **Discretization `L²` norm bound (Section 5.6, Eq. `‖D_w‖₂²`):**
`E[(T_r[sin(w Y)] - e^{-ω v w² / 2} sin(r w Y))²] ≤ ∏ A(w a_j) - 2 e^{-ω v w² / 2} ∏ B(w a_j) + e^{-ω v w²}`. -/
theorem E_T_sin_sub_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r w : ℝ) :
    let ω := 1 - r ^ 2
    let v := pow_sum a 2
    E (fun x => (T r (fun y => Real.sin (w * radSum a y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)) ^ 2) ≤
      (∏ j : ι, (1 - ω * Real.sin (w * a j) ^ 2)) -
      2 * Real.exp (-(ω * v * w ^ 2 / 2)) *
        (∏ j : ι, (Real.cos (w * a j) * Real.cos (r * w * a j) +
                   r * Real.sin (w * a j) * Real.sin (r * w * a j))) +
      Real.exp (-(ω * v * w ^ 2)) := by
  intro ω v
  set e0 : ℝ := Real.exp (-(ω * v * w ^ 2 / 2))
  have he0_sq : e0 ^ 2 = Real.exp (-(ω * v * w ^ 2)) := by
    dsimp [e0]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hle_both :
      E (fun x => (T r (fun y => Real.sin (w * radSum a y)) x - e0 * Real.sin (r * w * radSum a x)) ^ 2) ≤
      E (fun x => (T r (fun y => Real.cos (w * radSum a y)) x - e0 * Real.cos (r * w * radSum a x)) ^ 2 +
                  (T r (fun y => Real.sin (w * radSum a y)) x - e0 * Real.sin (r * w * radSum a x)) ^ 2) :=
    E_mono fun x => by linarith [sq_nonneg (T r (fun y => Real.cos (w * radSum a y)) x - e0 * Real.cos (r * w * radSum a x))]
  refine hle_both.trans (le_of_eq ?_)
  have hexpand : ∀ x : ι → Bool,
      (T r (fun y => Real.cos (w * radSum a y)) x - e0 * Real.cos (r * w * radSum a x)) ^ 2 +
      (T r (fun y => Real.sin (w * radSum a y)) x - e0 * Real.sin (r * w * radSum a x)) ^ 2 =
      (T r (fun y => Real.cos (w * radSum a y)) x ^ 2 + T r (fun y => Real.sin (w * radSum a y)) x ^ 2) +
      (-2 * e0) * (T r (fun y => Real.cos (w * radSum a y)) x * Real.cos (r * w * radSum a x) +
                   T r (fun y => Real.sin (w * radSum a y)) x * Real.sin (r * w * radSum a x)) +
      e0 ^ 2 := fun x => by
    have hsc := Real.sin_sq_add_cos_sq (r * w * radSum a x)
    nlinarith [hsc]
  simp_rw [hexpand, T_cos_sq_add_T_sin_sq]
  rw [E_add, E_add, E_const, E_smul, E_const, E_T_cross_trig, he0_sq]
  dsimp [ω, e0]; ring

/-! ## 5. Finite Taylor Bounds for `cos` and One-Sided `u⁶` Remainders `K_A, K_B` -/

section TaylorCos

private lemma sin_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  let f : ℝ → ℝ := fun x => x - Real.sin x
  have hf' : ∀ x, HasDerivAt f (1 - Real.cos x) x := fun x =>
    (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun x => (hf' x).differentiableAt)
    (fun x => by rw [(hf' x).deriv]; linarith [Real.cos_le_one x])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono ht; dsimp [f] at this; linarith

private lemma cos_ge_poly2 {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  let f : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
  have hf' : ∀ x, HasDerivAt f (x - Real.sin x) x := fun x => by
    have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by simp)
    exact ((Real.hasDerivAt_cos x).sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [sin_le_self_of_nonneg hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma sin_ge_poly3 {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let f : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hf' : ∀ x, HasDerivAt f (Real.cos x - (1 - x ^ 2 / 2)) x := fun x => by
    have h3 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - x ^ 2 / 2) x :=
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by simp; ring)
    exact (Real.hasDerivAt_sin x).sub h3
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [cos_ge_poly2 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma cos_le_poly4 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
  have hf' : ∀ x, HasDerivAt f (Real.sin x - (x - x ^ 3 / 6)) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24) (-x + x ^ 3 / 6) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by simp; ring)
    exact (hp.sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [sin_ge_poly3 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma sin_le_poly5 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let f : ℝ → ℝ := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
  have hf' : ∀ x, HasDerivAt f ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120) (1 - x ^ 2 / 2 + x ^ 4 / 24) x :=
      (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).congr_deriv (by simp; ring)
    exact hp.sub (Real.hasDerivAt_sin x)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [cos_le_poly4 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma cos_ge_poly6 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  let f : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
  have hf' : ∀ x, HasDerivAt f ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720)
        (-(x - x ^ 3 / 6 + x ^ 5 / 120)) x :=
      ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).congr_deriv
        (by simp; ring)
    exact ((Real.hasDerivAt_cos x).sub hp).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [sin_le_poly5 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma sin_ge_poly7 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  let f : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)
  have hf' : ∀ x, HasDerivAt f (Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040)
        (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) x :=
      ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).congr_deriv
        (by simp; ring)
    exact (Real.hasDerivAt_sin x).sub hp
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [cos_ge_poly6 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma cos_le_poly8 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  let f : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x
  have hf' : ∀ x, HasDerivAt f (Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320)
        (-(x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) x :=
      (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).congr_deriv (by simp; ring)
    exact (hp.sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [sin_ge_poly7 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma log_one_sub_le_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => (-t - t ^ 2 / 2 - t ^ 3 / 3) - Real.log (1 - t)
  have hf' : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt f (t ^ 3 / (1 - t)) t := by
    intro t ht
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have hp : HasDerivAt (fun z : ℝ => -z - z ^ 2 / 2 - z ^ 3 / 3) (-1 - t - t ^ 2) t :=
      (((hasDerivAt_id t).neg.sub ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by simp)
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - t)) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1mt
      exact h1.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
    refine (hp.sub hlog).congr_deriv ?_
    field_simp [h1mt]; ring
  have hmono : MonotoneOn f (Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hf' t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hf' t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact div_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.2]))
  have h0 : f 0 = 0 := by simp [f]
  have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [h0] at this; dsimp [f] at this; linarith

private lemma neg_log_one_sub_le_cube_rem {y y_max : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ y_max) (hym : y_max < 1) :
    -Real.log (1 - y) ≤ y + y ^ 2 / 2 + y ^ 3 / (3 * (1 - y_max)) := by
  let f : ℝ → ℝ := fun t => (t + t ^ 2 / 2 + t ^ 3 / (3 * (1 - y_max))) + Real.log (1 - t)
  have hf' : ∀ t ∈ Icc (0 : ℝ) y, HasDerivAt f (t ^ 2 * (1 / (1 - y_max) - 1 / (1 - t))) t := by
    intro t ht
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have h1mm : 1 - y_max ≠ 0 := by linarith
    have hp : HasDerivAt (fun z : ℝ => z + z ^ 2 / 2 + z ^ 3 / (3 * (1 - y_max)))
        (1 + t + t ^ 2 / (1 - y_max)) t := by
      have h3 := (hasDerivAt_pow 3 t).div_const (3 * (1 - y_max))
      refine (((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).add h3).congr_deriv ?_
      field_simp [h1mm]; ring
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - t)) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1mt
      exact h1.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
    refine (hp.add hlog).congr_deriv ?_
    field_simp [h1mt, h1mm]; ring
  have hmono : MonotoneOn f (Icc 0 y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hf' t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hf' t ⟨ht.1.le, ht.2.le⟩).deriv]
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        have h1mm : 0 < 1 - y_max := by linarith
        have hdiv : 1 / (1 - t) ≤ 1 / (1 - y_max) := one_div_le_one_div_of_le h1mm (by linarith [ht.2])
        exact mul_nonneg (sq_nonneg t) (by linarith))
  have h0 : f 0 = 0 := by simp [f]
  have := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  rw [h0] at this; dsimp [f] at this; linarith

/-- Closed-form `R_A(u)` upper bound (Proposition 5.6, `closed_form_u6_consts_arb`):
for `r ∈ (0, 1)`, `ω = 1 - r²`, `c_{A,4} = ω (3 r² - 1) / 6`, `0 ≤ u ≤ u₁`, and `1 - u₁²/3 > 0`:
`log(1 - ω sin² u) + ω u² - c_{A,4} u⁴ ≤ K_A(r, u₁) u⁶`. -/
theorem remainder_A_le {r u₁ u : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ u₁) (hu1_cond : 0 < 1 - u₁ ^ 2 / 3) :
    let ω := 1 - r ^ 2
    let cA4 := ω * (3 * r ^ 2 - 1) / 6
    let KA_val := ω * (u₁ ^ 2 / 315 - 2 / 45) + ω ^ 2 / 3 - ω ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3
    0 < 1 - ω * Real.sin u ^ 2 ∧
    Real.log (1 - ω * Real.sin u ^ 2) + ω * u ^ 2 - cA4 * u ^ 4 ≤ KA_val * u ^ 6 := by
  intro ω cA4 KA_val
  have hω0 : 0 < ω := by dsimp [ω]; nlinarith
  have hω1 : ω < 1 := by dsimp [ω]; nlinarith
  set s : ℝ := Real.sin u ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by
    have := Real.sin_sq_add_cos_sq u; dsimp [s]; nlinarith [sq_nonneg (Real.cos u)]
  have h1mωs : 0 < 1 - ω * s := by nlinarith
  refine ⟨h1mωs, ?_⟩
  have hs_eq : s = (1 - Real.cos (2 * u)) / 2 := by
    have hsc := Real.sin_sq_add_cos_sq u
    dsimp [s]; rw [Real.cos_two_mul']; linarith
  have h2u : 0 ≤ 2 * u := by linarith
  have hc2 := cos_ge_poly2 h2u
  have hc4 := cos_le_poly4 h2u
  have hc8 := cos_le_poly8 h2u
  have hs_le_u2 : s ≤ u ^ 2 := by rw [hs_eq]; linarith
  have hs_ge_u4 : u ^ 2 - u ^ 4 / 3 ≤ s := by rw [hs_eq]; linarith
  have hs_ge_u8 : u ^ 2 - u ^ 4 / 3 + 2 / 45 * u ^ 6 - 1 / 315 * u ^ 8 ≤ s := by
    rw [hs_eq]; linarith
  have hu2_le : u ^ 2 ≤ u₁ ^ 2 := sq_le_sq' (by linarith) hu1
  have hrem1 : (2 / 45 - u₁ ^ 2 / 315) * u ^ 6 ≤ s - u ^ 2 + u ^ 4 / 3 := by
    have : u ^ 8 ≤ u₁ ^ 2 * u ^ 6 := by
      have h := mul_le_mul_of_nonneg_right hu2_le (pow_nonneg hu0 6)
      linarith [show u ^ 2 * u ^ 6 = u ^ 8 by ring]
    linarith
  have hrem2 : -(2 / 3) * u ^ 6 ≤ s ^ 2 - u ^ 4 := by
    have hsum : s + u ^ 2 ≤ 2 * u ^ 2 := by linarith
    have hdiff : -(u ^ 4 / 3) ≤ s - u ^ 2 := by linarith
    have hneg : 0 ≤ u ^ 2 - s := by linarith
    have hmul : (u ^ 2 - s) * (s + u ^ 2) ≤ (u ^ 4 / 3) * (2 * u ^ 2) :=
      mul_le_mul (by linarith) hsum (by positivity) (by positivity)
    linarith [show (u ^ 2 - s) * (s + u ^ 2) = u ^ 4 - s ^ 2 by ring,
      show (u ^ 4 / 3) * (2 * u ^ 2) = (2 / 3) * u ^ 6 by ring]
  have hrem3 : (1 - u₁ ^ 2 / 3) ^ 3 * u ^ 6 ≤ s ^ 3 := by
    have h1 : (1 - u₁ ^ 2 / 3) * u ^ 2 ≤ s := by
      have hu4 : u ^ 4 ≤ u₁ ^ 2 * u ^ 2 := by
        have := mul_le_mul_of_nonneg_right hu2_le (sq_nonneg u)
        linarith [show u ^ 2 * u ^ 2 = u ^ 4 by ring]
      linarith
    have hcube := pow_le_pow_left₀ (mul_nonneg hu1_cond.le (sq_nonneg u)) h1 3
    rw [mul_pow] at hcube
    linarith [show (u ^ 2) ^ 3 = u ^ 6 by ring]
  have hlog := log_one_sub_le_cube (mul_nonneg hω0.le hs0) (by linarith : ω * s < 1)
  have hcA4_eq : cA4 = ω / 3 - ω ^ 2 / 2 := by dsimp [cA4, ω]; ring
  have hcombine : -ω * s - (ω * s) ^ 2 / 2 - (ω * s) ^ 3 / 3 + ω * u ^ 2 - cA4 * u ^ 4 =
      -ω * (s - u ^ 2 + u ^ 4 / 3) - (ω ^ 2 / 2) * (s ^ 2 - u ^ 4) - (ω ^ 3 / 3) * s ^ 3 := by
    rw [hcA4_eq]; ring
  have hb1 : -ω * (s - u ^ 2 + u ^ 4 / 3) ≤ ω * (u₁ ^ 2 / 315 - 2 / 45) * u ^ 6 := by
    have := mul_le_mul_of_nonneg_left hrem1 hω0.le
    linarith
  have hb2 : -(ω ^ 2 / 2) * (s ^ 2 - u ^ 4) ≤ (ω ^ 2 / 3) * u ^ 6 := by
    have := mul_le_mul_of_nonneg_left hrem2 (div_nonneg (sq_nonneg ω) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hb3 : -(ω ^ 3 / 3) * s ^ 3 ≤ -(ω ^ 3 / 3) * (1 - u₁ ^ 2 / 3) ^ 3 * u ^ 6 := by
    have := mul_le_mul_of_nonneg_left hrem3 (div_nonneg (pow_nonneg hω0.le 3) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  dsimp [KA_val]
  linarith

/-- Closed-form `-R_B(u)` upper bound (Proposition 5.6, `closed_form_u6_consts_arb`):
for `r ∈ (0, 1)`, `0 ≤ u ≤ u₁`, `a₄ ≥ a₆ u₁²`, and `a₂ u₁² < 1`:
`-log(B(u)) - (ω/2) u² + c_{B,4} u⁴ ≤ K_B(r, u₁) u⁶`. -/
theorem neg_remainder_B_le {r u₁ u : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ u₁)
    (ha46 : 30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2)
    (hy_lt1 : ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1) :
    let ω := 1 - r ^ 2
    let a2 := ω / 2
    let a4 := ω * (1 + 3 * r ^ 2) / 24
    let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
    let cB4 := ω * (3 * r ^ 2 - 1) / 12
    let B_u := Real.cos u * Real.cos (r * u) + r * Real.sin u * Real.sin (r * u)
    let KB_val := a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 +
      a6 ^ 2 / 2 * u₁ ^ 6 + a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2))
    0 < B_u ∧ -Real.log B_u - a2 * u ^ 2 + cB4 * u ^ 4 ≤ KB_val * u ^ 6 := by
  intro ω a2 a4 a6 cB4 B_u KB_val
  have hω0 : 0 < ω := by dsimp [ω]; nlinarith
  have ha2_nn : 0 ≤ a2 := by dsimp [a2]; linarith
  have ha4_nn : 0 ≤ a4 := by dsimp [a4]; positivity
  have ha6_nn : 0 ≤ a6 := by dsimp [a6]; positivity
  have hu1_nn : 0 ≤ u₁ := hu0.trans hu1
  have hu2_le : u ^ 2 ≤ u₁ ^ 2 := sq_le_sq' (by linarith) hu1
  -- Rewrite `B_u = ((1+r)/2) cos((1-r) u) + ((1-r)/2) cos((1+r) u)`.
  have hB_eq : B_u = ((1 + r) / 2) * Real.cos ((1 - r) * u) + ((1 - r) / 2) * Real.cos ((1 + r) * u) := by
    dsimp [B_u]
    have h1 : (1 - r) * u = u - r * u := by ring
    have h2 : (1 + r) * u = u + r * u := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  set y : ℝ := 1 - B_u
  have hy0 : 0 ≤ y := by
    dsimp [y]; rw [hB_eq]
    have h1 := Real.cos_le_one ((1 - r) * u)
    have h2 := Real.cos_le_one ((1 + r) * u)
    nlinarith
  have hc6_m := cos_ge_poly6 (mul_nonneg (by linarith : 0 ≤ 1 - r) hu0)
  have hc6_p := cos_ge_poly6 (mul_nonneg (by linarith : 0 ≤ 1 + r) hu0)
  have hy_ub_poly : y ≤ a2 * u ^ 2 - a4 * u ^ 4 + a6 * u ^ 6 := by
    dsimp [y, a2, a4, a6, ω]; rw [hB_eq]
    have h1 : 0 ≤ (1 + r) / 2 := by linarith
    have h2 : 0 ≤ (1 - r) / 2 := by linarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hc6_m h1) (mul_le_mul_of_nonneg_left hc6_p h2)
    have hpoly :
        ((1 + r) / 2) * (1 - ((1 - r) * u) ^ 2 / 2 + ((1 - r) * u) ^ 4 / 24 - ((1 - r) * u) ^ 6 / 720) +
        ((1 - r) / 2) * (1 - ((1 + r) * u) ^ 2 / 2 + ((1 + r) * u) ^ 4 / 24 - ((1 + r) * u) ^ 6 / 720) =
        1 - ((1 - r ^ 2) / 2 * u ^ 2 - (1 - r ^ 2) * (1 + 3 * r ^ 2) / 24 * u ^ 4 +
             (1 - r ^ 2) * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720 * u ^ 6) := by ring
    linarith
  have ha4_ge_a6 : a6 * u₁ ^ 2 ≤ a4 := by
    dsimp [a4, a6]; nlinarith [hω0]
  have hy_le_a2u2 : y ≤ a2 * u ^ 2 := by
    have : a6 * u ^ 6 ≤ a4 * u ^ 4 := by
      calc a6 * u ^ 6 = (a6 * u ^ 2) * u ^ 4 := by ring
        _ ≤ (a6 * u₁ ^ 2) * u ^ 4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_le ha6_nn) (pow_nonneg hu0 4)
        _ ≤ a4 * u ^ 4 := mul_le_mul_of_nonneg_right ha4_ge_a6 (pow_nonneg hu0 4)
    linarith
  have hy_le_max : y ≤ a2 * u₁ ^ 2 := hy_le_a2u2.trans (mul_le_mul_of_nonneg_left hu2_le ha2_nn)
  have hB_pos : 0 < B_u := by dsimp [y, a2, ω] at hy_le_max; linarith
  refine ⟨hB_pos, ?_⟩
  have hlog := neg_log_one_sub_le_cube_rem hy0 hy_le_max hy_lt1
  rw [show 1 - y = B_u by dsimp [y]; ring] at hlog
  -- Bound `y²` and `y³` cleanly.
  have hy2 : y ^ 2 ≤ a2 ^ 2 * u ^ 4 - 2 * a2 * a4 * u ^ 6 +
      (a4 ^ 2 + 2 * a2 * a6) * u₁ ^ 2 * u ^ 6 + a6 ^ 2 * u₁ ^ 6 * u ^ 6 := by
    have hsq := pow_le_pow_left₀ hy0 hy_ub_poly 2
    have hexp : (a2 * u ^ 2 - a4 * u ^ 4 + a6 * u ^ 6) ^ 2 =
        a2 ^ 2 * u ^ 4 - 2 * a2 * a4 * u ^ 6 + (a4 ^ 2 + 2 * a2 * a6) * u ^ 8 -
        2 * a4 * a6 * u ^ 10 + a6 ^ 2 * u ^ 12 := by ring
    have hu8 : u ^ 8 ≤ u₁ ^ 2 * u ^ 6 := by
      have := mul_le_mul_of_nonneg_right hu2_le (pow_nonneg hu0 6)
      linarith [show u ^ 2 * u ^ 6 = u ^ 8 by ring]
    have hu12 : u ^ 12 ≤ u₁ ^ 6 * u ^ 6 := by
      have h6 : u ^ 6 ≤ u₁ ^ 6 := pow_le_pow_left₀ hu0 hu1 6
      have := mul_le_mul_of_nonneg_right h6 (pow_nonneg hu0 6)
      linarith [show u ^ 6 * u ^ 6 = u ^ 12 by ring]
    have hdrop : 0 ≤ 2 * a4 * a6 * u ^ 10 := by positivity
    have hterm1 : (a4 ^ 2 + 2 * a2 * a6) * u ^ 8 ≤ (a4 ^ 2 + 2 * a2 * a6) * (u₁ ^ 2 * u ^ 6) :=
      mul_le_mul_of_nonneg_left hu8 (by positivity)
    have hterm2 : a6 ^ 2 * u ^ 12 ≤ a6 ^ 2 * (u₁ ^ 6 * u ^ 6) :=
      mul_le_mul_of_nonneg_left hu12 (sq_nonneg _)
    linarith
  have hy3 : y ^ 3 ≤ a2 ^ 3 * u ^ 6 := by
    have h := pow_le_pow_left₀ hy0 hy_le_a2u2 3
    rw [mul_pow] at h
    linarith [show (u ^ 2) ^ 3 = u ^ 6 by ring]
  have h1m : 0 < 3 * (1 - a2 * u₁ ^ 2) := by dsimp [a2, ω]; linarith
  have hy3_div : y ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) * u ^ 6 := by
    have := div_le_div_of_nonneg_right hy3 h1m.le
    linarith [show a2 ^ 3 * u ^ 6 / (3 * (1 - a2 * u₁ ^ 2)) =
      a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) * u ^ 6 by ring]
  have hcB4_cancel : (a2 ^ 2 / 2 - a4 + cB4) * u ^ 4 = 0 := by
    have h0 : a2 ^ 2 / 2 - a4 + cB4 = 0 := by dsimp [a2, a4, cB4, ω]; ring
    rw [h0, zero_mul]
  dsimp [KB_val]
  linarith

end TaylorCos

end YuQ9.Tails


