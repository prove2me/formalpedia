-- Prove2me | Definitions.hex_cd.hex_7e.Def_YuQ9_Base97_Stein
-- name    : YuQ9_Base97_Stein
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:31:21.479052+00:00
-- url     : https://prove2.me/theorems/cd7eaa9c-8c90-53e7-b618-8f68f8e83ecf
-- title:
--   YuQ9.Base97.Stein: verbatim lift of upstream YuQ9/Base97/Stein.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Base97/Stein.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 44 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 563-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_8a.hex_a7.Def_YuQ9_HC_Forward
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_5e.hex_f2.Def_YuQ9_Base97_SteinCertSound
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Lemma 3.2: Peano–Stein–Fejér Khintchine Bound & Certified Stein-Kernel Bootstrap

This module proves Lemma 3.2 (Parts 1, 2, and 3) of the end-to-end proof and connects it directly
to `YuQ9.Base97.SectionLaw` (supplying Rows 76–96, `island_khintchine`, `refined`, and `stein97`):

1. **Elementary Calculus & Peano–Stein Decomposition**:
   - `abs_peano_identity`: `(|w + a| + |w - a|)/2 - (1/(2a)) ∫_{-a}^a |w + z| dz = (a/2) max 0 (1 - w²/a²)`.
   - `steinG_peano_identity`: second-order Peano integral remainder for `steinG`.
   - Coordinate-flip averaging on `{±1}^ι` giving the exact Stein decomposition of `E|W| - a₀`.
2. **Fejér Kernel Majorization & Reflection Folding**:
   - `max_zero_one_sub_le_fejer`: `max 0 (1 - y²/u²) ≤ K_{π/(2δ)}(y)` for `0 < |u| ≤ δ`.
   - `fejer_integral_eq`: `K_a(y) = (2/T) ∫_0^T (1 - ξ/T) cos(ξ y) dξ` (`T = 2 a`).
   - `E_cos_radSum`: `E[cos(ξ W)] = ∏_i cos(ξ u_i)`.
   - `E_fejer_radSum_le`: reflection folding on `[0, π/δ]` yields
     `E[K_{π/(2δ)}(W_{-i})] ≤ a₀ δ / √(1 - u_i²)`.
3. **Master Bound & Lemma 3.2 Parts (1), (2), (3)**:
   - `khintchine_stein_master`: if `0 ≤ I ≤ 3/4` and `I ≤ E[steinI 3 |W_{-i} + z|]` for all
     `|z| ≤ |u_i|` (`u_i ≠ 0`), then `E|W| ≤ a₀ (1 + (1/(2√(1 - δ²)) - I/3) δ²)`.
   - `khintchine_stein_part1`: basic cap (`I = 0`).
   - `khintchine_stein_part2`: refined cap (`I = 3/8` via convexity of `steinI 3` + `steinI_three_one_gt`).
   - `khintchine_stein_part3`: Stein-kernel bootstrap using all 5 certified minorants `minorant_le_steinI3`.
4. **`SectionLaw` Khintchine & Tangent-Row Bridge**:
   - `SectionLaw.w_le_E_abs_lin`, `SectionLaw.khintchine_basic`, `SectionLaw.khintchine_refined`,
     `SectionLaw.khintchine_stein97`, and `SectionLaw.khintchine_tangent_linear`.
-/

namespace YuQ9.Base97.Stein

open Finset MeasureTheory QStab YuQ9.HC YuQ9.Base97 YuQ9.Base97.SteinCert

/-! ## Part 1: Elementary Trigonometric & Exponential Bounds -/

/-- `sin t ≥ t - t³ / 6` for all `t ≥ 0`. -/
lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  -- Step 1: `t - sin t ≥ 0` on `[0, ∞)` (derivative `1 - cos u ≥ 0`).
  have h1 : ∀ u ≥ 0, Real.sin u ≤ u := fun u hu => Real.sin_le hu
  -- Step 2: `cos u ≥ 1 - u² / 2` on `[0, ∞)` (derivative `-sin u + u ≥ 0`).
  have h2 : ∀ u ≥ 0, 1 - u ^ 2 / 2 ≤ Real.cos u := by
    intro u hu
    let f : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (x - Real.sin x) x := fun x => by
      have ha : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
        refine (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).congr_deriv ?_; ring
      refine ((Real.hasDerivAt_cos x).sub ha).congr_deriv ?_; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun x => (hf_deriv x).continuousAt).continuousOn
        (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hf_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          linarith [h1 x hx0])
    have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
    dsimp [f] at hle; norm_num at hle; linarith
  -- Step 3: `sin u - (u - u³ / 6) ≥ 0` on `[0, ∞)` (derivative `cos u - (1 - u² / 2) ≥ 0`).
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2)) x := fun x => by
    have ha : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
      refine ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv ?_; ring
    exact (Real.hasDerivAt_sin x).sub ha
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith [h2 x hx0])
  have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  dsimp [g] at hle; norm_num at hle; linarith

/-- `cos θ ≤ exp(-θ² / 2)` for all `θ ∈ [0, π / 2]`. -/
lemma cos_le_exp_neg_half_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.cos θ ≤ Real.exp (-(θ ^ 2 / 2)) := by
  -- First show `x * cos x ≤ sin x` on `[0, π / 2]` (derivative `-x * sin x ≤ 0`).
  have haux : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x - Real.sin x ≤ 0 := by
    intro x hx
    let ψ : ℝ → ℝ := fun u => u * Real.cos u - Real.sin u
    have hψ : ∀ u : ℝ, HasDerivAt ψ (-u * Real.sin u) u := fun u => by
      refine (((hasDerivAt_id' u).mul (Real.hasDerivAt_cos u)).sub (Real.hasDerivAt_sin u)).congr_deriv ?_
      ring
    have hanti : AntitoneOn ψ (Set.Icc 0 (Real.pi / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
        (continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt).continuousOn
        (fun u _ => (hψ u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hψ u).deriv]
          rw [interior_Icc] at hu
          have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2, Real.pi_pos])
          nlinarith [hu.1])
    have hle := hanti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ hx hx.1
    dsimp [ψ] at hle; norm_num at hle; linarith
  -- Now `φ(u) = exp(u² / 2) * cos u` has derivative `exp(u² / 2) * (u * cos u - sin u) ≤ 0`.
  let φ : ℝ → ℝ := fun u => Real.exp (u ^ 2 / 2) * Real.cos u
  have hφ : ∀ u : ℝ, HasDerivAt φ (Real.exp (u ^ 2 / 2) * (u * Real.cos u - Real.sin u)) u := fun u => by
    have he : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (Real.exp (u ^ 2 / 2) * u) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        refine ((hasDerivAt_pow 2 u).div_const 2).congr_deriv ?_; ring
      exact hsq.exp
    refine (he.mul (Real.hasDerivAt_cos u)).congr_deriv ?_; ring
  have hanti : AntitoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (continuous_iff_continuousAt.mpr fun u => (hφ u).continuousAt).continuousOn
      (fun u _ => (hφ u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hφ u).deriv]
        rw [interior_Icc] at hu
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (haux u ⟨hu.1.le, hu.2.le⟩))
  have hle := hanti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨h0, h1⟩ h0
  dsimp [φ] at hle
  norm_num at hle
  have hpos : 0 < Real.exp (θ ^ 2 / 2) := Real.exp_pos _
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hpos]
  linarith

/-- Reflection comparison for `cos`: for `v ∈ [0, 1]` and `t ∈ [0, π / 2]`,
`|cos (v * (π - t))| ≤ cos (v * t)`. -/
lemma abs_cos_pi_sub_le {v t : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    |Real.cos (v * (Real.pi - t))| ≤ Real.cos (v * t) := by
  have hvt0 : 0 ≤ v * t := mul_nonneg hv0 ht0
  have hvt1 : v * t ≤ Real.pi / 2 := by nlinarith
  have h1 : v * t ≤ v * (Real.pi - t) := by nlinarith
  have h2 : v * (Real.pi - t) ≤ Real.pi - v * t := by nlinarith [Real.pi_pos]
  have hpi : Real.pi - v * t ≤ Real.pi := by linarith
  have hupper : Real.cos (v * (Real.pi - t)) ≤ Real.cos (v * t) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hvt0, by linarith⟩ ⟨le_trans hvt0 h1, le_trans h2 hpi⟩ h1
  have hlower : -Real.cos (v * t) ≤ Real.cos (v * (Real.pi - t)) := by
    rw [← Real.cos_pi_sub]
    exact Real.strictAntiOn_cos.antitoneOn ⟨le_trans hvt0 h1, le_trans h2 hpi⟩ ⟨by linarith, hpi⟩ h2
  exact abs_le.mpr ⟨hlower, hupper⟩

/-! ## Part 2: Peano Identities for `|·|` and `steinG` -/

/-- Exact Peano identity for `|·|`: for `a > 0` and any `w ∈ ℝ`,
`(|w + a| + |w - a|) / 2 - (1 / (2 a)) * ∫_{-a}^a |w + z| dz = (a / 2) * max 0 (1 - w² / a²)`. -/
lemma abs_peano_identity {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (|w + a| + |w - a|) / 2 - (1 / (2 * a)) * ∫ z in (-a)..a, |w + z| =
      (a / 2) * max 0 (1 - w ^ 2 / a ^ 2) := by
  have hlin : ∀ u v : ℝ, ∫ z in u..v, (w + z) = w * (v - u) + (v ^ 2 - u ^ 2) / 2 := fun u v => by
    have hid : IntervalIntegrable (fun z : ℝ => z) volume u v := continuous_id.intervalIntegrable u v
    rw [intervalIntegral.integral_add intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have hneg : ∀ u v : ℝ, ∫ z in u..v, -(w + z) = -(w * (v - u) + (v ^ 2 - u ^ 2) / 2) := fun u v => by
    rw [intervalIntegral.integral_neg, hlin]
  rcases le_or_gt a w with haw | hwa
  · -- Case `w ≥ a`: `w + z ≥ 0` on `[-a, a]`.
    have hint : ∫ z in (-a)..a, |w + z| = 2 * a * w := by
      have hcongr : ∫ z in (-a)..a, |w + z| = ∫ z in (-a)..a, (w + z) := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [Set.uIcc_of_le (by linarith)] at hz
        exact abs_of_nonneg (by linarith [hz.1])
      rw [hcongr, hlin]; ring
    have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 0 := by
      apply max_eq_left
      rw [sub_nonpos, one_le_div (sq_pos_of_pos ha)]
      nlinarith
    rw [hint, hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    field_simp [ha.ne']; ring
  · rcases le_or_gt w (-a) with hwna | hawn
    · -- Case `w ≤ -a`: `w + z ≤ 0` on `[-a, a]`.
      have hint : ∫ z in (-a)..a, |w + z| = -2 * a * w := by
        have hcongr : ∫ z in (-a)..a, |w + z| = ∫ z in (-a)..a, -(w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonpos (by linarith [hz.2])
        rw [hcongr, hneg]; ring
      have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div (sq_pos_of_pos ha)]
        nlinarith
      rw [hint, hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      field_simp [ha.ne']; ring
    · -- Case `-a < w < a`: split at `z = -w ∈ (-a, a)`.
      have hcont : Continuous (fun z : ℝ => |w + z|) :=
        continuous_abs.comp (continuous_const.add continuous_id)
      have hsplit : ∫ z in (-a)..a, |w + z| =
          (∫ z in (-a)..(-w), |w + z|) + ∫ z in (-w)..a, |w + z| :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-a) (-w)) (hcont.intervalIntegrable (-w) a)).symm
      have hL : ∫ z in (-a)..(-w), |w + z| = (a - w) ^ 2 / 2 := by
        have hcongr : ∫ z in (-a)..(-w), |w + z| = ∫ z in (-a)..(-w), -(w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonpos (by linarith [hz.2])
        rw [hcongr, hneg]; ring
      have hR : ∫ z in (-w)..a, |w + z| = (a + w) ^ 2 / 2 := by
        have hcongr : ∫ z in (-w)..a, |w + z| = ∫ z in (-w)..a, (w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonneg (by linarith [hz.1])
        rw [hcongr, hlin]; ring
      have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 1 - w ^ 2 / a ^ 2 := by
        apply max_eq_right
        rw [sub_nonneg, div_le_one (sq_pos_of_pos ha)]
        nlinarith
      rw [hsplit, hL, hR, hmax, abs_of_pos (by linarith), abs_of_neg (by linarith)]
      field_simp [ha.ne']; ring

/-- Second-order Peano integral identity for `steinG`: for `a > 0` and any `w ∈ ℝ`,
`(steinG (w + a) + steinG (w - a)) / 2 - (1 / (2 a)) * ∫_{-a}^a steinG (w + z) dz
  = ∫_{-a}^a ((a² - z²) / (4 a)) * steinG'' (w + z) dz`. -/
lemma steinG_peano_identity {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (steinG (w + a) + steinG (w - a)) / 2 - (1 / (2 * a)) * ∫ z in (-a)..a, steinG (w + z) =
      ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (w + z) := by
  have hcont_g : Continuous (fun z : ℝ => steinG (w + z)) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_steinG x).continuousAt).comp
      (continuous_const.add continuous_id)
  have hcont_g' : Continuous (fun z : ℝ => steinG' (w + z)) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_steinG' x).continuousAt).comp
      (continuous_const.add continuous_id)
  have hcont_g'' : Continuous (fun z : ℝ => steinG'' (w + z)) := by
    have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
      fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
    have hcomp : Continuous (fun z : ℝ => steinI 3 |w + z|) :=
      hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
        (fun z => Set.mem_Ici.mpr (abs_nonneg _))
    exact continuous_const.mul hcomp
  -- IBP 1: `∫_{-a}^a (z / (2a)) * steinG'(w + z) dz`
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z : ℝ => z / (2 * a)) (v := fun z : ℝ => steinG (w + z))
    (u' := fun _ : ℝ => 1 / (2 * a)) (v' := fun z : ℝ => steinG' (w + z))
    (a := -a) (b := a)
    (fun z _ => ((hasDerivAt_id' z).div_const (2 * a)).congr_deriv (by ring))
    (fun z _ => ((hasDerivAt_steinG (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
    intervalIntegrable_const (hcont_g'.intervalIntegrable (-a) a)
  -- IBP 2: `∫_{-a}^a ((a² - z²) / (4a)) * steinG''(w + z) dz`
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z : ℝ => (a ^ 2 - z ^ 2) / (4 * a)) (v := fun z : ℝ => steinG' (w + z))
    (u' := fun z : ℝ => -z / (2 * a)) (v' := fun z : ℝ => steinG'' (w + z))
    (a := -a) (b := a)
    (fun z _ => by
      refine ((((hasDerivAt_pow 2 z).const_sub (a ^ 2)).div_const (4 * a))).congr_deriv ?_
      field_simp [ha.ne']; ring)
    (fun z _ => ((hasDerivAt_steinG' (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
    ((continuous_id.neg.div_const (2 * a)).intervalIntegrable (-a) a)
    (hcont_g''.intervalIntegrable (-a) a)
  have hbd2 : ((a ^ 2 - a ^ 2) / (4 * a)) * steinG' (w + a) -
      ((a ^ 2 - (-a) ^ 2) / (4 * a)) * steinG' (w + -a) = 0 := by ring
  rw [hbd2, zero_sub] at hibp2
  have hneg_int : ∫ x in (-a)..a, (-x / (2 * a)) * steinG' (w + x) =
      -(∫ x in (-a)..a, (x / (2 * a)) * steinG' (w + x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ => by ring
  rw [hneg_int, neg_neg] at hibp2
  have hbd1 : (a / (2 * a)) * steinG (w + a) - (-a / (2 * a)) * steinG (w + -a) =
      (steinG (w + a) + steinG (w - a)) / 2 := by
    rw [← sub_eq_add_neg]; field_simp [ha.ne']; ring
  rw [hbd1, intervalIntegral.integral_const_mul] at hibp1
  linarith

/-! ## Part 3: Fejér Kernel Majorization & Reflection Folding -/

/-- Fejér kernel `K_a(y) = (sin(a y) / (a y))²` (with `K_a(0) = 1`). -/
noncomputable def fejerK (a y : ℝ) : ℝ :=
  if a * y = 0 then 1 else (Real.sin (a * y) / (a * y)) ^ 2

lemma fejerK_nonneg (a y : ℝ) : 0 ≤ fejerK a y := by
  unfold fejerK; split_ifs <;> positivity

/-- Majorization: for `0 < |u| ≤ δ` and `a = π / (2 δ)`,
`max 0 (1 - y² / u²) ≤ fejerK a y`. -/
lemma max_zero_one_sub_le_fejerK {u δ : ℝ} (hu : 0 < |u|) (huδ : |u| ≤ δ) (y : ℝ) :
    max 0 (1 - y ^ 2 / u ^ 2) ≤ fejerK (Real.pi / (2 * δ)) y := by
  have hδ : 0 < δ := lt_of_lt_of_le hu huδ
  set a : ℝ := Real.pi / (2 * δ)
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  rcases le_or_gt (1 - y ^ 2 / u ^ 2) 0 with hle | hpos
  · rw [max_eq_left hle]; exact fejerK_nonneg a y
  · rw [max_eq_right hpos.le]
    by_cases hy : y = 0
    · subst hy; unfold fejerK; simp
    · have hay_ne : a * y ≠ 0 := mul_ne_zero ha.ne' hy
      unfold fejerK; rw [if_neg hay_ne]
      set t : ℝ := a * |y|
      have ht_pos : 0 < t := mul_pos ha (abs_pos.mpr hy)
      have hsq_eq : (Real.sin (a * y) / (a * y)) ^ 2 = (Real.sin t / t) ^ 2 := by
        rcases lt_or_gt_of_ne hy with hyn | hyp
        · have h1 : t = -(a * y) := by dsimp [t]; rw [abs_of_neg hyn]; ring
          rw [h1, Real.sin_neg]; ring
        · have h1 : t = a * y := by dsimp [t]; rw [abs_of_pos hyp]
          rw [h1]
      rw [hsq_eq]
      -- Since `y² < u² ≤ δ²`, `t = (π/2) * (|y|/δ) < π/2 < √6`, so `1 - t²/6 > 0`.
      have hy_lt_δ : |y| < δ := by
        have h1 : y ^ 2 < u ^ 2 := by
          have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mp hu.ne')
          exact (div_lt_one hu2).mp (by linarith)
        have h2 : |y| ^ 2 < δ ^ 2 := by
          rw [sq_abs]; nlinarith [sq_abs u, huδ, hu]
        nlinarith [abs_nonneg y]
      have ht_lt : t < Real.pi / 2 := by
        dsimp [t, a]
        calc Real.pi / (2 * δ) * |y| < Real.pi / (2 * δ) * δ := by gcongr
          _ = Real.pi / 2 := by field_simp [hδ.ne']
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h1sub : 0 ≤ 1 - t ^ 2 / 6 := by nlinarith [Real.pi_pos]
      have hsin_div : 1 - t ^ 2 / 6 ≤ Real.sin t / t := by
        rw [le_div_iff₀ ht_pos]
        have := sin_ge_sub_cube ht_pos.le
        linarith
      have hsq_le : 1 - t ^ 2 / 3 ≤ (Real.sin t / t) ^ 2 := by
        have h1 : (1 - t ^ 2 / 6) ^ 2 ≤ (Real.sin t / t) ^ 2 :=
          sq_le_sq' (by linarith) hsin_div
        have h2 : 1 - t ^ 2 / 3 ≤ (1 - t ^ 2 / 6) ^ 2 := by nlinarith
        linarith
      have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos]
      have ht2_le : t ^ 2 / 3 ≤ y ^ 2 / u ^ 2 := by
        have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mp hu.ne')
        have hu2_le : u ^ 2 ≤ δ ^ 2 := by rw [← sq_abs u]; nlinarith [hu, huδ]
        have h1 : t ^ 2 / 3 = (Real.pi ^ 2 / 12) * (y ^ 2 / δ ^ 2) := by
          dsimp [t, a]; rw [mul_pow, sq_abs]; field_simp [hδ.ne']; ring
        rw [h1]
        have h2 : (Real.pi ^ 2 / 12) * (y ^ 2 / δ ^ 2) ≤ 1 * (y ^ 2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h3 : y ^ 2 / δ ^ 2 ≤ y ^ 2 / u ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg y) hu2 hu2_le
        linarith
      linarith

/-- Fourier representation of the Fejér kernel: for `a > 0` and `T = 2 a`,
`fejerK a y = (2 / T) * ∫ ξ in 0..T, (1 - ξ / T) * cos (ξ * y)`. -/
lemma fejerK_eq_integral {a : ℝ} (ha : 0 < a) (y : ℝ) :
    fejerK a y = (2 / (2 * a)) * ∫ ξ in (0 : ℝ)..(2 * a), (1 - ξ / (2 * a)) * Real.cos (ξ * y) := by
  set T : ℝ := 2 * a
  have hT : 0 < T := by positivity
  by_cases hy : y = 0
  · subst hy
    unfold fejerK
    simp only [mul_zero, ↓reduceIte, Real.cos_zero, mul_one]
    have hid : IntervalIntegrable (fun ξ : ℝ => ξ / T) volume 0 T := (continuous_id.div_const T).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_id]
    field_simp [hT.ne']; ring
  · have hay : a * y ≠ 0 := mul_ne_zero ha.ne' hy
    unfold fejerK; rw [if_neg hay]
    -- IBP: `u(ξ) = 1 - ξ/T`, `v(ξ) = sin(ξ y) / y`
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun ξ : ℝ => 1 - ξ / T) (v := fun ξ : ℝ => Real.sin (ξ * y) / y)
      (u' := fun _ : ℝ => -(1 / T)) (v' := fun ξ : ℝ => Real.cos (ξ * y))
      (a := 0) (b := T)
      (fun ξ _ => by
        refine (((hasDerivAt_id' ξ).div_const T).const_sub 1).congr_deriv ?_; ring)
      (fun ξ _ => by
        have h1 := ((Real.hasDerivAt_sin (ξ * y)).comp ξ ((hasDerivAt_id' ξ).mul_const y)).congr_deriv
          (show Real.cos (ξ * y) * (1 * y) = Real.cos (ξ * y) * y by ring)
        refine (h1.div_const y).congr_deriv ?_; field_simp [hy])
      intervalIntegrable_const
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T)
    have hbd : (1 - T / T) * (Real.sin (T * y) / y) - (1 - 0 / T) * (Real.sin (0 * y) / y) = 0 := by
      rw [div_self hT.ne']; simp
    rw [hbd, zero_sub] at hibp
    have hint_sin : ∫ ξ in (0 : ℝ)..T, Real.sin (ξ * y) = (1 - Real.cos (T * y)) / y := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ξ : ℝ => -Real.cos (ξ * y) / y) (f' := fun ξ : ℝ => Real.sin (ξ * y))
        (a := 0) (b := T)
        (fun ξ _ => by
          have h1 := ((Real.hasDerivAt_cos (ξ * y)).comp ξ ((hasDerivAt_id' ξ).mul_const y)).congr_deriv
            (show -Real.sin (ξ * y) * (1 * y) = -Real.sin (ξ * y) * y by ring)
          refine ((h1.neg).div_const y).congr_deriv ?_; field_simp [hy])
        ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T)
      rw [zero_mul, Real.cos_zero] at hftc
      rw [hftc]; ring
    have hpull : ∫ ξ in (0 : ℝ)..T, -(1 / T) * (Real.sin (ξ * y) / y) =
        -(1 / (T * y)) * ∫ ξ in (0 : ℝ)..T, Real.sin (ξ * y) := by
      have hrew : (fun ξ : ℝ => -(1 / T) * (Real.sin (ξ * y) / y)) =
          fun ξ => -(1 / (T * y)) * Real.sin (ξ * y) := funext fun ξ => by ring
      rw [hrew, intervalIntegral.integral_const_mul]
    rw [hpull, hint_sin] at hibp
    -- `1 - cos(2 a y) = 2 sin²(a y)`
    have hcos2 : 1 - Real.cos (T * y) = 2 * Real.sin (a * y) ^ 2 := by
      have h2 : T * y = 2 * (a * y) := by dsimp [T]; ring
      rw [h2, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (a * y)]
    rw [hibp, hcos2]
    dsimp [T]
    field_simp [ha.ne', hy]

/-- Characteristic function of a Rademacher sum: `E[cos (ξ * radSum w x)] = ∏ i, cos (ξ * w i)`. -/
lemma E_cos_radSum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (ξ : ℝ) :
    E (fun x => Real.cos (ξ * radSum w x)) = ∏ i : ι, Real.cos (ξ * w i) := by
  revert w
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ w : α → ℝ, E (fun x => Real.cos (ξ * radSum w x)) = ∏ i : α, Real.cos (ξ * w i)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w
    have h1 := hα (w ∘ e)
    have hE : E (fun x : α → Bool => Real.cos (ξ * radSum (w ∘ e) x)) =
        E (fun y : β → Bool => Real.cos (ξ * radSum w y)) := by
      have hrew : (fun x : α → Bool => Real.cos (ξ * radSum (w ∘ e) x)) =
          fun x => (fun y : β → Bool => Real.cos (ξ * radSum w y)) (x ∘ e.symm) :=
        funext fun x => by rw [QStab.HC.radSum_comp_equiv]
      rw [hrew, QStab.HC.E_comp_equiv e (fun y : β → Bool => Real.cos (ξ * radSum w y))]
    have hP : ∏ i : α, Real.cos (ξ * (w ∘ e) i) = ∏ j : β, Real.cos (ξ * w j) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    rw [← hE, ← hP]; exact h1
  · intro α _ _ hEmp w
    rw [QStab.HC.E_of_isEmpty (x := fun a => hEmp.elim a)]; simp [radSum]
  · intro α _ _ ih w
    rw [QStab.HC.E_option, QStab.HC.E_half_add, Fintype.prod_option]
    have hrew : (fun x : α → Bool =>
        (Real.cos (ξ * radSum w (QStab.HC.ocons true x)) +
         Real.cos (ξ * radSum w (QStab.HC.ocons false x))) / 2) =
        fun x => Real.cos (ξ * w none) * Real.cos (ξ * radSum (fun i => w (some i)) x) := by
      funext x
      rw [QStab.HC.radSum_ocons, QStab.HC.radSum_ocons]
      simp only [sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, mul_add, mul_neg]
      rw [Real.cos_add, ← sub_eq_add_neg, Real.cos_sub]; ring
    rw [hrew, E_smul, ih (fun i => w (some i))]

/-- **Reflection-folding Fejér bound**: for any Rademacher vector `v : ι → ℝ` with
`∀ j, |v j| ≤ δ` (`δ > 0`) and `s = ∑ j, v j ^ 2 > 0`,
`E[fejerK (π / (2 δ)) (radSum v)] ≤ a0 * δ / √s`. -/
theorem E_fejerK_radSum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) (hv : ∀ j, |v j| ≤ δ) (hs : 0 < pow_sum v 2) :
    E (fun x => fejerK (Real.pi / (2 * δ)) (radSum v x)) ≤ a0 * δ / Real.sqrt (pow_sum v 2) := by
  set a : ℝ := Real.pi / (2 * δ)
  set T : ℝ := 2 * a
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  have hT : 0 < T := by positivity
  have hT_eq : T = Real.pi / δ := by dsimp [T, a]; field_simp [hδ.ne']
  have hT2_eq : T / 2 = Real.pi / (2 * δ) := by dsimp [T, a]; ring
  -- Step 1: express `E[fejerK a (radSum v)]` as `(2 / T) * ∫_0^T (1 - ξ/T) ∏_j cos(ξ v_j) dξ`.
  have hE_int : E (fun x => fejerK a (radSum v x)) =
      (2 / T) * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * ∏ j : ι, Real.cos (ξ * v j) := by
    have hstep1 : E (fun x => fejerK a (radSum v x)) =
        (2 / T) * E (fun x => ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * Real.cos (ξ * radSum v x)) := by
      rw [← E_smul]; congr 1; funext x; exact fejerK_eq_integral ha (radSum v x)
    rw [hstep1]; congr 1
    -- Swap finite expectation `E` with `∫_0^T`.
    unfold E
    rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_div]
    · refine intervalIntegral.integral_congr fun ξ _ => ?_
      have hcs := E_cos_radSum v ξ
      unfold E at hcs
      rw [← hcs, ← Finset.mul_sum]; ring
    · intro x _
      exact ((continuous_const.sub (continuous_id.div_const T)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 T
  rw [hE_int]
  -- Step 2: split `[0, T]` into `[0, T/2]` and `[T/2, T]` and fold `ξ ↦ T - ξ`.
  set F : ℝ → ℝ := fun ξ => ∏ j : ι, Real.cos (ξ * v j)
  have hF_cont : Continuous F :=
    continuous_finsetProd _ fun j _ => Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hG_cont : Continuous (fun ξ : ℝ => (1 - ξ / T) * F ξ) :=
    (continuous_const.sub (continuous_id.div_const T)).mul hF_cont
  have hsplit : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ =
      (∫ ξ in (0 : ℝ)..(T / 2), (1 - ξ / T) * F ξ) + ∫ ξ in (T / 2)..T, (1 - ξ / T) * F ξ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable 0 (T / 2)) (hG_cont.intervalIntegrable (T / 2) T)).symm
  have hfold : ∫ ξ in (T / 2)..T, (1 - ξ / T) * F ξ =
      ∫ ξ in (0 : ℝ)..(T / 2), (ξ / T) * F (T - ξ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u => (1 - u / T) * F u) T (a := 0) (b := T / 2)
    have h1 : T - T / 2 = T / 2 := by ring
    rw [sub_zero, h1] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    have h2 : 1 - (T - ξ) / T = ξ / T := by field_simp [hT.ne']; ring
    rw [h2]
  have hsum_fold : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ =
      ∫ ξ in (0 : ℝ)..(T / 2), ((1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ)) := by
    rw [hsplit, hfold, ← intervalIntegral.integral_add]
    · exact hG_cont.intervalIntegrable 0 (T / 2)
    · exact ((continuous_id.div_const T).mul (hF_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 (T / 2)
  -- Step 3: pointwise bound on `[0, T / 2]`: `(1 - ξ/T) F(ξ) + (ξ/T) F(T - ξ) ≤ exp(-s ξ² / 2)`.
  have hpt : ∀ ξ ∈ Set.Icc (0 : ℝ) (T / 2),
      (1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ) ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hξ.1
    have hξ1 : ξ ≤ T / 2 := hξ.2
    have hF_le : F ξ ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
      have hterm : ∀ j : ι, 0 ≤ Real.cos (ξ * v j) ∧ Real.cos (ξ * v j) ≤ Real.exp (-(v j ^ 2 * ξ ^ 2 / 2)) := by
        intro j
        have habs : ξ * |v j| ≤ Real.pi / 2 := by
          have : ξ * |v j| ≤ (Real.pi / (2 * δ)) * δ := by
            rw [← hT2_eq]; exact mul_le_mul hξ1 (hv j) (abs_nonneg _) (by positivity)
          linarith [show Real.pi / (2 * δ) * δ = Real.pi / 2 by field_simp [hδ.ne']]
        have hcos_eq : Real.cos (ξ * v j) = Real.cos (ξ * |v j|) := by
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        rw [hcos_eq]
        refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg hξ0 (abs_nonneg (v j)), Real.pi_pos], habs⟩, ?_⟩
        have hcle := cos_le_exp_neg_half_sq (mul_nonneg hξ0 (abs_nonneg (v j))) habs
        have hsq : (ξ * |v j|) ^ 2 = v j ^ 2 * ξ ^ 2 := by rw [mul_pow, sq_abs]; ring
        rwa [hsq] at hcle
      calc F ξ = ∏ j : ι, Real.cos (ξ * v j) := rfl
        _ ≤ ∏ j : ι, Real.exp (-(v j ^ 2 * ξ ^ 2 / 2)) :=
            Finset.prod_le_prod (fun j _ => (hterm j).1) (fun j _ => (hterm j).2)
        _ = Real.exp (∑ j : ι, -(v j ^ 2 * ξ ^ 2 / 2)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
            congr 1; unfold pow_sum
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    have hF_refl : F (T - ξ) ≤ F ξ := by
      have hterm : ∀ j : ι, |Real.cos ((T - ξ) * v j)| ≤ Real.cos (ξ * v j) := by
        intro j
        have hcos_eq1 : |Real.cos ((T - ξ) * v j)| = |Real.cos ((|v j| / δ) * (Real.pi - δ * ξ))| := by
          have harg : (|v j| / δ) * (Real.pi - δ * ξ) = (T - ξ) * |v j| := by
            rw [hT_eq]; field_simp [hδ.ne']
          rw [harg]
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        have hcos_eq2 : Real.cos (ξ * v j) = Real.cos ((|v j| / δ) * (δ * ξ)) := by
          have harg : (|v j| / δ) * (δ * ξ) = ξ * |v j| := by field_simp [hδ.ne']
          rw [harg]
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        rw [hcos_eq1, hcos_eq2]
        exact abs_cos_pi_sub_le (div_nonneg (abs_nonneg _) hδ.le) ((div_le_one hδ).mpr (hv j))
          (mul_nonneg hδ.le hξ0) (by
            have : δ * ξ ≤ δ * (Real.pi / (2 * δ)) := mul_le_mul_of_nonneg_left (hT2_eq ▸ hξ1) hδ.le
            linarith [show δ * (Real.pi / (2 * δ)) = Real.pi / 2 by field_simp [hδ.ne']])
      calc F (T - ξ) ≤ |F (T - ξ)| := le_abs_self _
        _ = ∏ j : ι, |Real.cos ((T - ξ) * v j)| := by
            dsimp [F]; rw [Finset.abs_prod]
        _ ≤ ∏ j : ι, Real.cos (ξ * v j) :=
            Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hterm j)
        _ = F ξ := rfl
    have hw1 : 0 ≤ 1 - ξ / T := by
      have : ξ / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hT (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith
    have hw2 : 0 ≤ ξ / T := div_nonneg hξ0 hT.le
    calc (1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ)
        ≤ (1 - ξ / T) * F ξ + (ξ / T) * F ξ := by nlinarith
      _ = F ξ := by ring
      _ ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := hF_le
  -- Step 4: integrate `exp(-s ξ² / 2)` on `[0, T/2] ⊆ (0, ∞)` and evaluate the Gaussian integral.
  have hgauss_int : ∫ ξ in (0 : ℝ)..(T / 2), Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) ≤
      Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ T / 2)]
    have hrew : (fun ξ : ℝ => Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2))) =
        fun ξ => Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2) := funext fun ξ => by ring_nf
    rw [hrew]
    have hdom : IntegrableOn (fun ξ : ℝ => Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < pow_sum v 2 / 2)).integrableOn
    calc ∫ ξ in Set.Ioc (0 : ℝ) (T / 2), Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2)
        ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2) :=
          setIntegral_mono_set hdom (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
            (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ = Real.sqrt (Real.pi / (pow_sum v 2 / 2)) / 2 := integral_gaussian_Ioi (pow_sum v 2 / 2)
      _ = Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
          congr 1; field_simp [hs.ne']; ring
  have hint_le : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ ≤ Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
    rw [hsum_fold]
    refine le_trans (intervalIntegral.integral_mono_on (by positivity) ?_ ?_ hpt) hgauss_int
    · exact (hG_cont.add ((continuous_id.div_const T).mul
        (hF_cont.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 (T / 2)
    · exact (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_pow 2)).div_const 2).neg)).intervalIntegrable 0 (T / 2)
  calc (2 / T) * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ
      ≤ (2 / T) * Real.sqrt (Real.pi / (2 * pow_sum v 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = a0 * δ / Real.sqrt (pow_sum v 2) := by
        rw [hT_eq, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        unfold a0
        have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hsqrt_s : 0 < Real.sqrt (pow_sum v 2) := Real.sqrt_pos.mpr hs
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hδ.ne', Real.pi_ne_zero, hsqrt_pi.ne', hsqrt_2.ne', hsqrt_s.ne']
        nlinarith [hpi_sq, h2_sq]

/-! ## Part 4: Coordinate-Flip Decomposition & Master Peano–Stein–Fejér Theorem -/

/-- Flip coordinate `i` on `ι → Bool`. -/
def flipCoord {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) : ι → Bool :=
  Function.update x i (!x i)

lemma flipCoord_involutive {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (flipCoord i) := by
  intro x; funext j; unfold flipCoord
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma E_flipCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) :
    E (fun x => f (flipCoord i x)) = E f := by
  unfold E
  congr 1
  exact Fintype.sum_equiv (Equiv.ofBijective (flipCoord i) (flipCoord_involutive i).bijective)
    _ _ (fun _ => rfl)

/-- Leave-one-out Rademacher sum `W_{-i}` with weight `u i` zeroed out. -/
def radWithout {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) (x : ι → Bool) : ℝ :=
  radSum (Function.update u i 0) x

lemma radSum_eq_radWithout_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (x : ι → Bool) :
    radSum u x = radWithout u i x + u i * sgn (x i) := by
  unfold radWithout radSum
  have h1 := Finset.add_sum_erase Finset.univ (fun j => u j * sgn (x j)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => Function.update u i 0 j * sgn (x j)) (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, Function.update u i 0 j * sgn (x j) =
      ∑ j ∈ Finset.univ.erase i, u j * sgn (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, zero_mul, zero_add, herase] at h2
  linarith

lemma radWithout_flipCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (x : ι → Bool) :
    radWithout u i (flipCoord i x) = radWithout u i x := by
  unfold radWithout radSum flipCoord
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma pow_sum_update_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    pow_sum (Function.update u i 0) 2 = pow_sum u 2 - u i ^ 2 := by
  unfold pow_sum
  have h1 := Finset.add_sum_erase Finset.univ (fun j => u j ^ 2) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => Function.update u i 0 j ^ 2) (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, Function.update u i 0 j ^ 2 =
      ∑ j ∈ Finset.univ.erase i, u j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, zero_pow (by norm_num), zero_add, herase] at h2
  linarith

/-- Averaging over coordinate `i`: `E[f(W)] = E[(f(W_{-i} + |u_i|) + f(W_{-i} - |u_i|)) / 2]`. -/
lemma E_comp_radSum_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (f : ℝ → ℝ) :
    E (fun x => f (radSum u x)) =
      E (fun x => (f (radWithout u i x + |u i|) + f (radWithout u i x - |u i|)) / 2) := by
  have havg : E (fun x => f (radSum u x)) =
      E (fun x => (f (radSum u x) + f (radSum u (flipCoord i x))) / 2) := by
    rw [← QStab.HC.E_half_add, E_flipCoord i (fun x => f (radSum u x))]; ring
  rw [havg]
  congr 1; funext x
  rw [radSum_eq_radWithout_add u i x, radSum_eq_radWithout_add u i (flipCoord i x),
    radWithout_flipCoord]
  have hf : flipCoord i x i = !x i := by simp [flipCoord]
  rw [hf]
  cases x i <;> rcases le_or_gt 0 (u i) with hu | hu <;>
    simp [sgn, abs_of_nonneg, abs_of_neg, hu] <;> ring_nf

/-- Odd averaging over coordinate `i`: for `u i ≠ 0`,
`E[(X_i / u_i) * steinS (W)] = E[(1 / (2 |u_i|)) * ∫_{-|u_i|}^{|u_i|} steinS' (W_{-i} + z) dz]`. -/
lemma E_coord_steinS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {i : ι} (hui : u i ≠ 0) :
    E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
      E (fun x => (1 / (2 * |u i|)) * ∫ z in (-|u i|)..|u i|, steinS' (radWithout u i x + z)) := by
  have havg : E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
      E (fun x => ((sgn (x i) / u i) * steinS (radSum u x) +
        (sgn (flipCoord i x i) / u i) * steinS (radSum u (flipCoord i x))) / 2) := by
    rw [← QStab.HC.E_half_add, E_flipCoord i (fun x => (sgn (x i) / u i) * steinS (radSum u x))]; ring
  rw [havg]
  congr 1; funext x
  rw [radSum_eq_radWithout_add u i x, radSum_eq_radWithout_add u i (flipCoord i x),
    radWithout_flipCoord]
  have hf : flipCoord i x i = !x i := by simp [flipCoord]
  rw [hf]
  set w := radWithout u i x
  set a := |u i|
  have ha : 0 < a := abs_pos.mpr hui
  have hftc : ∫ z in (-a)..a, steinS' (w + z) = steinS (w + a) - steinS (w - a) := by
    have hcont : Continuous (fun z : ℝ => steinS' (w + z)) := by
      have hS' : Continuous steinS' := by
        have heq : steinS' = fun y => |y| + steinG y := funext steinS'_eq
        rw [heq]
        exact continuous_abs.add (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_steinG y).continuousAt)
      exact hS'.comp (continuous_const.add continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ => steinS (w + z)) (f' := fun z : ℝ => steinS' (w + z))
      (a := -a) (b := a)
      (fun z _ => ((hasDerivAt_steinS (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
      (hcont.intervalIntegrable (-a) a)
    rwa [← sub_eq_add_neg] at h
  rw [hftc]
  cases x i <;> rcases lt_or_gt_of_ne hui with hlt | hgt
  · have ha_eq : a = -u i := abs_of_neg hlt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_false, ← sub_eq_add_neg, sub_neg_eq_add]; field_simp [hui]; ring
  · have ha_eq : a = u i := abs_of_pos hgt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_false, ← sub_eq_add_neg]; field_simp [hui]; ring
  · have ha_eq : a = -u i := abs_of_neg hlt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_true, ← sub_eq_add_neg, sub_neg_eq_add]; field_simp [hui]; ring
  · have ha_eq : a = u i := abs_of_pos hgt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_true, ← sub_eq_add_neg]; field_simp [hui]; ring

/-- **Master Peano–Stein–Fejér Khintchine Bound**:
for any normalized Rademacher sum `W = ∑ u_i X_i` (`∑ u_i² = 1`, `∀ i, |u_i| ≤ δ`, `0 < δ < 1`)
and any lower bound `I ∈ [0, 3 / 4]` satisfying `I ≤ E[steinI 3 |W_{-i} + z|]` for every `u_i ≠ 0`
and every deterministic `|z| ≤ |u_i|`,
`E|W| ≤ a₀ * (1 + (1 / (2 * √(1 - δ²)) - I / 3) * δ²)`. -/
theorem khintchine_stein_master {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} {δ I : ℝ}
    (hnorm : pow_sum u 2 = 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu : ∀ i, |u i| ≤ δ)
    (hI0 : 0 ≤ I) (hI34 : I ≤ 3 / 4)
    (hI_lb : ∀ (i : ι), u i ≠ 0 → ∀ z : ℝ, |z| ≤ |u i| →
      I ≤ E (fun x => steinI 3 |radWithout u i x + z|)) :
    E (fun x => |radSum u x|) ≤
      a0 * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2) := by
  -- Step 1: Stein identity `E|W| - a₀ = ∑_i u_i² * E[s'(W) - (X_i / u_i) s(W)]`.
  have hstein_decomp : E (fun x => |radSum u x|) - a0 =
      ∑ i : ι, if u i = 0 then 0 else
        u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x))) := by
    have h1 : E (fun x => |radSum u x|) - a0 =
        E (fun x => steinS' (radSum u x)) - E (fun x => radSum u x * steinS (radSum u x)) := by
      rw [← E_const (ι := ι) a0, ← E_sub, ← E_sub]
      congr 1; funext x; linarith [stein_eq (radSum u x)]
    have h2 : E (fun x => radSum u x * steinS (radSum u x)) =
        ∑ i : ι, u i * E (fun x => sgn (x i) * steinS (radSum u x)) := by
      have hrew : (fun x => radSum u x * steinS (radSum u x)) =
          fun x => ∑ i : ι, u i * (sgn (x i) * steinS (radSum u x)) := by
        funext x; unfold radSum; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, E_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [E_smul]
    have h3 : E (fun x => steinS' (radSum u x)) =
        ∑ i : ι, u i ^ 2 * E (fun x => steinS' (radSum u x)) := by
      rw [← Finset.sum_mul]; unfold pow_sum at hnorm; rw [hnorm, one_mul]
    rw [h1, h2]
    conv_lhs => rw [h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hui : u i = 0
    · rw [if_pos hui, hui]; ring
    · rw [if_neg hui]
      have hrew : (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
          fun x => (1 / u i) * (sgn (x i) * steinS (radSum u x)) := funext fun x => by ring
      rw [hrew, E_smul]; field_simp [hui]
  -- Step 2: bound each nonzero coordinate term `T_i` by
  -- `a₀ * (δ / (2 √(1 - δ²)) * |u_i|³ - (I / 3) * u_i⁴)`.
  have hcoord : ∀ i : ι,
      (if u i = 0 then 0 else
        u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x)))) ≤
      a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) := by
    intro i
    by_cases hui : u i = 0
    · rw [if_pos hui, hui, abs_zero]; norm_num
    · rw [if_neg hui]
      set a := |u i|
      have ha : 0 < a := abs_pos.mpr hui
      have ha_le : a ≤ δ := hu i
      have h1sub : 0 < 1 - δ ^ 2 := by nlinarith
      have h1sub_i : 0 < 1 - u i ^ 2 := by
        have : u i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (u i)]; nlinarith
        linarith
      -- Rewrite the coordinate difference using `E_comp_radSum_coord` and `E_coord_steinS`.
      have hdiff_eq : E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
          (a / 2) * E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) +
          E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) := by
        rw [E_comp_radSum_coord u i steinS', E_coord_steinS u hui, ← E_sub, ← E_smul, ← E_add]
        congr 1; funext x
        have hs1 := steinS'_eq (radWithout u i x + a)
        have hs2 := steinS'_eq (radWithout u i x - a)
        have hcont_abs : Continuous (fun z : ℝ => |radWithout u i x + z|) :=
          continuous_abs.comp (continuous_const.add continuous_id)
        have hcont_g : Continuous (fun z : ℝ => steinG (radWithout u i x + z)) :=
          (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_steinG y).continuousAt).comp
            (continuous_const.add continuous_id)
        have hint_split : ∫ z in (-a)..a, steinS' (radWithout u i x + z) =
            (∫ z in (-a)..a, |radWithout u i x + z|) + ∫ z in (-a)..a, steinG (radWithout u i x + z) := by
          have hrew : (fun z : ℝ => steinS' (radWithout u i x + z)) =
              fun z => |radWithout u i x + z| + steinG (radWithout u i x + z) :=
            funext fun z => steinS'_eq _
          rw [hrew, intervalIntegral.integral_add (hcont_abs.intervalIntegrable (-a) a)
            (hcont_g.intervalIntegrable (-a) a)]
        rw [hs1, hs2, hint_split]
        have hp1 := abs_peano_identity ha (radWithout u i x)
        have hp2 := steinG_peano_identity ha (radWithout u i x)
        have ha2 : a ^ 2 = u i ^ 2 := sq_abs (u i)
        rw [ha2] at hp1
        linarith
      -- Bound Term I via Fejér majorization + reflection folding.
      have hterm1 : E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) ≤
          a0 * δ / Real.sqrt (1 - δ ^ 2) := by
        have hmaj : E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) ≤
            E (fun x => fejerK (Real.pi / (2 * δ)) (radWithout u i x)) :=
          E_mono fun x => max_zero_one_sub_le_fejerK ha ha_le (radWithout u i x)
        have hpow_i : pow_sum (Function.update u i 0) 2 = 1 - u i ^ 2 := by
          rw [pow_sum_update_zero, hnorm]
        have hv_le : ∀ j, |Function.update u i 0 j| ≤ δ := fun j => by
          by_cases h : j = i
          · subst h; simp [hδ0.le]
          · rw [Function.update_of_ne h]; exact hu j
        have hfej := E_fejerK_radSum_le hδ0 hv_le (by rw [hpow_i]; exact h1sub_i)
        rw [hpow_i] at hfej
        have hsqrt_mono : Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt (1 - u i ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : u i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (u i)]; nlinarith
          linarith
        have hdiv_le : a0 * δ / Real.sqrt (1 - u i ^ 2) ≤ a0 * δ / Real.sqrt (1 - δ ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg a0_pos.le hδ0.le) (Real.sqrt_pos.mpr h1sub) hsqrt_mono
        exact le_trans hmaj (le_trans hfej hdiv_le)
      -- Bound Term II using `hI_lb` and `∫_{-a}^a (a² - z²) / (4 a) dz = a² / 3`.
      have hterm2 : E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) ≤
          -a0 * (a ^ 2 / 3) * I := by
        -- Swap finite `E` and `∫_{-a}^a`.
        have hswap : E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) =
            ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) *
              E (fun x => steinI 3 |radWithout u i x + z|) := by
          unfold E
          rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_div]
          · refine intervalIntegral.integral_congr fun z _ => ?_
            unfold steinG''
            rw [← Finset.mul_sum]
            simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
            ring
          · intro x _
            have hcont_g'' : Continuous (fun z : ℝ => steinG'' (radWithout u i x + z)) := by
              have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
                fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
              have hcomp : Continuous (fun z : ℝ => steinI 3 |radWithout u i x + z|) :=
                hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
                  (fun z => Set.mem_Ici.mpr (abs_nonneg _))
              exact continuous_const.mul hcomp
            exact (((continuous_const.sub (continuous_pow 2)).div_const (4 * a)).mul
              hcont_g'').intervalIntegrable (-a) a
        rw [hswap]
        have hker_int : ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) = a ^ 2 / 3 := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
            ((continuous_pow 2).intervalIntegrable (-a) a),
            intervalIntegral.integral_const, smul_eq_mul, integral_pow]
          field_simp [ha.ne']; ring
        have hle_int : ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) *
            E (fun x => steinI 3 |radWithout u i x + z|) ≤
            ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I := by
          apply intervalIntegral.integral_mono_on (by linarith)
          · have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
              fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
            have hE_cont : Continuous (fun z : ℝ => E (fun x => steinI 3 |radWithout u i x + z|)) := by
              unfold E
              exact (continuous_finsetSum _ fun x _ =>
                hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
                  (fun z => Set.mem_Ici.mpr (abs_nonneg _))).div_const _
            exact ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div_const (4 * a))).mul
              hE_cont).intervalIntegrable (-a) a
          · exact ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div_const (4 * a))).mul
              continuous_const).intervalIntegrable (-a) a
          · intro z hz
            have hza : |z| ≤ a := abs_le.mpr hz
            have hker_nn : 0 ≤ (a ^ 2 - z ^ 2) / (4 * a) :=
              div_nonneg (by rw [← sq_abs z]; nlinarith [abs_nonneg z]) (by positivity)
            have hneg_le : -a0 * ((a ^ 2 - z ^ 2) / (4 * a)) ≤ 0 := by
              nlinarith [a0_pos]
            exact mul_le_mul_of_nonpos_left (hI_lb i hui z hza) hneg_le
        have hrhs : ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I = -a0 * (a ^ 2 / 3) * I := by
          have hrew : (fun z : ℝ => (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I) =
              fun z => (-a0 * I) * ((a ^ 2 - z ^ 2) / (4 * a)) := funext fun z => by ring
          rw [hrew, intervalIntegral.integral_const_mul, hker_int]; ring
        linarith
      rw [hdiff_eq]
      have ha2 : a ^ 2 = u i ^ 2 := sq_abs (u i)
      have ha3 : u i ^ 2 * a = |u i| ^ 3 := by rw [← ha2]; dsimp [a]; ring
      have ha4 : u i ^ 2 * a ^ 2 = u i ^ 4 := by rw [ha2]; ring
      calc u i ^ 2 * ((a / 2) * E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) +
              E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)))
          ≤ u i ^ 2 * ((a / 2) * (a0 * δ / Real.sqrt (1 - δ ^ 2)) + (-a0 * (a ^ 2 / 3) * I)) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity)) hterm2
        _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * (u i ^ 2 * a) - (I / 3) * (u i ^ 2 * a ^ 2)) := by ring
        _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) := by rw [ha3, ha4]
  -- Step 3: sum over `i`, apply Cauchy–Schwarz `S₄ ≥ S₃²`, and maximize over `S₃ ∈ [0, δ]`.
  set S3 : ℝ := ∑ i : ι, |u i| ^ 3
  set S4 : ℝ := ∑ i : ι, u i ^ 4
  have hsum_le : E (fun x => |radSum u x|) - a0 ≤
      a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4) := by
    rw [hstein_decomp]
    calc ∑ i : ι, (if u i = 0 then 0 else u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
            E (fun x => (sgn (x i) / u i) * steinS (radSum u x))))
        ≤ ∑ i : ι, a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS3_le : S3 ≤ δ := by
    calc S3 = ∑ i : ι, |u i| * u i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [← sq_abs (u i)]; ring
      _ ≤ ∑ i : ι, δ * u i ^ 2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)
      _ = δ * pow_sum u 2 := by rw [← Finset.mul_sum]; rfl
      _ = δ := by rw [hnorm, mul_one]
  have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg fun i _ => by positivity
  have hS4_ge : S3 ^ 2 ≤ S4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => |u i|) (fun i => u i ^ 2)
    have hL : ∑ i : ι, |u i| * u i ^ 2 = S3 :=
      Finset.sum_congr rfl fun i _ => by rw [← sq_abs (u i)]; ring
    have hR1 : ∑ i : ι, |u i| ^ 2 = 1 := by
      simpa [pow_sum, sq_abs] using hnorm
    have hR2 : ∑ i : ι, (u i ^ 2) ^ 2 = S4 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR1, hR2, one_mul] at hcs
    exact hcs
  -- On `S3 ∈ [0, δ]`, `c S3 - (I/3) S3² ≤ c δ - (I/3) δ²` since `c ≥ 1/2 ≥ (2I/3)` (as `I ≤ 3/4`).
  have hsqrt_le : Real.sqrt (1 - δ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hinv_ge : 1 ≤ 1 / Real.sqrt (1 - δ ^ 2) := (one_le_div hsqrt_pos).mpr hsqrt_le
  have hquad : δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4 ≤
      (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2 := by
    have h1 : δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4 ≤
        δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S3 ^ 2 := by nlinarith
    have hdiff : (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2 -
        (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S3 ^ 2) =
        (δ - S3) * (δ / (2 * Real.sqrt (1 - δ ^ 2)) - (I / 3) * (δ + S3)) := by ring
    have hfac2 : 0 ≤ δ / (2 * Real.sqrt (1 - δ ^ 2)) - (I / 3) * (δ + S3) := by
      have ha_ge : δ / 2 ≤ δ / (2 * Real.sqrt (1 - δ ^ 2)) := by
        have : δ / (2 * Real.sqrt (1 - δ ^ 2)) = (δ / 2) * (1 / Real.sqrt (1 - δ ^ 2)) := by ring
        rw [this]; nlinarith
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hS3_le) hfac2]
  have hfinal := mul_le_mul_of_nonneg_left hquad a0_pos.le
  linarith

/-! ## Part 5: Lemma 3.2 Parts (1), (2), and (3) -/

/-- Symmetry helper: `E[|W_{-i} + z|] ≤ E[|W|]` for deterministic `|z| ≤ |u_i|`. -/
lemma E_abs_radWithout_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) {z : ℝ} (hz : |z| ≤ |u i|) :
    E (fun x => |radWithout u i x + z|) ≤ E (fun x => |radSum u x|) := by
  -- Negation map `x ↦ fun j => !x j` negates `radWithout u i`.
  let negCube : (ι → Bool) → (ι → Bool) := fun x j => !x j
  have hneg_inv : Function.Involutive negCube := fun x => funext fun j => Bool.not_not (x j)
  have hE_neg : ∀ f : (ι → Bool) → ℝ, E (fun x => f (negCube x)) = E f := fun f => by
    unfold E; congr 1
    exact Fintype.sum_equiv (Equiv.ofBijective negCube hneg_inv.bijective) _ _ (fun _ => rfl)
  have hrad_neg : ∀ x, radWithout u i (negCube x) = -radWithout u i x := fun x => by
    unfold radWithout radSum negCube
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases x j <;> simp [sgn]
  have hL : E (fun x => |radWithout u i x + z|) =
      E (fun x => (|radWithout u i x + z| + |-radWithout u i x + z|) / 2) := by
    have h1 := hE_neg (fun x => |radWithout u i x + z|)
    have h2 : (fun x => |radWithout u i (negCube x) + z|) = fun x => |-radWithout u i x + z| :=
      funext fun x => by rw [hrad_neg]
    rw [h2] at h1
    rw [← QStab.HC.E_half_add, h1]; ring
  rw [hL, E_comp_radSum_coord u i abs]
  apply E_mono; intro x
  -- Pointwise: `(|w + z| + |-w + z|) / 2 = max |w| |z| ≤ max |w| |u_i| = (|w + |u_i|| + |w - |u_i||) / 2`.
  have hmax_eq : ∀ w t : ℝ, (|w + t| + |w - t|) / 2 = max |w| |t| := fun w t => by
    rcases le_total 0 (w + t) with h1 | h1 <;> rcases le_total 0 (w - t) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]
      have hw : 0 ≤ w := by linarith
      have ht : |t| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg hw, max_eq_left ht]; ring
    · rw [abs_of_nonneg h1, abs_of_nonpos h2]
      have ht : 0 ≤ t := by linarith
      have hw : |w| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg ht, max_eq_right hw]; ring
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]
      have ht : t ≤ 0 := by linarith
      have hw : |w| ≤ -t := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_nonpos ht, max_eq_right hw]; ring
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]
      have hw : w ≤ 0 := by linarith
      have ht : |t| ≤ -w := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_nonpos hw, max_eq_left ht]; ring
  have h1 : (|radWithout u i x + z| + |-radWithout u i x + z|) / 2 = max |radWithout u i x| |z| := by
    have : |-radWithout u i x + z| = |radWithout u i x - z| := by
      rw [← abs_neg]; congr 1; ring
    rw [this, hmax_eq]
  have h2 : (|radWithout u i x + (|u i|)| + |radWithout u i x - (|u i|)|) / 2 = max |radWithout u i x| |u i| := by
    simpa [abs_abs] using hmax_eq (radWithout u i x) |u i|
  rw [h1, h2]
  exact max_le_max_left _ hz

/-- `E|W| ≤ 1` for any normalized Rademacher sum (`∑ u_i² = 1`). -/
lemma E_abs_radSum_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} (hnorm : pow_sum u 2 = 1) : E (fun x => |radSum u x|) ≤ 1 := by
  have hcs := QStab.HC.E_mul_sq_le (fun _ : ι → Bool => (1 : ℝ)) (fun x => |radSum u x|)
  have h1 : E (fun _ : ι → Bool => (1 : ℝ) ^ 2) = 1 := by simp [E_const]
  have h2 : E (fun x => |radSum u x| ^ 2) = 1 := by
    simp_rw [sq_abs]; rw [E_radSum_pow_two, hnorm]
  have h3 : E (fun x => (1 : ℝ) * |radSum u x|) = E (fun x => |radSum u x|) := by simp
  rw [h1, h2, h3, one_mul] at hcs
  nlinarith [QStab.HC.E_nonneg_of (fun x => abs_nonneg (radSum u x))]

/-- Moment identities for `W_{-i} + z` (`|z| ≤ |u_i| ≤ δbar`, `∑ u_j² = 1`). -/
lemma E_radWithout_add_sq_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} (hnorm : pow_sum u 2 = 1) (i : ι) {δbar z : ℝ} (hu : |u i| ≤ δbar) :
    1 - δbar ^ 2 ≤ E (fun x => (radWithout u i x + z) ^ 2) := by
  let negCube : (ι → Bool) → (ι → Bool) := fun x j => !x j
  have hneg_inv : Function.Involutive negCube := fun x => funext fun j => Bool.not_not (x j)
  have hodd : E (fun x => radWithout u i x) = 0 := by
    have h1 : E (fun x => radWithout u i (negCube x)) = E (fun x => radWithout u i x) := by
      unfold E; congr 1
      exact Fintype.sum_equiv (Equiv.ofBijective negCube hneg_inv.bijective) _ _ (fun _ => rfl)
    have h2 : (fun x => radWithout u i (negCube x)) = fun x => -radWithout u i x := funext fun x => by
      unfold radWithout radSum negCube; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by cases x j <;> simp [sgn]
    rw [h2, E_neg] at h1; linarith
  have hexp : (fun x => (radWithout u i x + z) ^ 2) =
      fun x => radWithout u i x ^ 2 + (2 * z) * radWithout u i x + z ^ 2 := funext fun x => by ring
  rw [hexp, E_add, E_add, E_smul, E_const, hodd]
  unfold radWithout
  rw [E_radSum_pow_two, pow_sum_update_zero, hnorm]
  have hu2 : u i ^ 2 ≤ δbar ^ 2 := by rw [← sq_abs (u i)]; nlinarith [abs_nonneg (u i)]
  nlinarith [sq_nonneg z]

lemma E_radWithout_add_pow4_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} (hnorm : pow_sum u 2 = 1) (i : ι) {z : ℝ} (hz : |z| ≤ |u i|) :
    E (fun x => (radWithout u i x + z) ^ 4) ≤ 3 := by
  let negCube : (ι → Bool) → (ι → Bool) := fun x j => !x j
  have hneg_inv : Function.Involutive negCube := fun x => funext fun j => Bool.not_not (x j)
  have hE_neg : ∀ f : (ι → Bool) → ℝ, E (fun x => f (negCube x)) = E f := fun f => by
    unfold E; congr 1
    exact Fintype.sum_equiv (Equiv.ofBijective negCube hneg_inv.bijective) _ _ (fun _ => rfl)
  have hrad_neg : ∀ x, radWithout u i (negCube x) = -radWithout u i x := fun x => by
    unfold radWithout radSum negCube; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by cases x j <;> simp [sgn]
  have hodd1 : E (fun x => radWithout u i x) = 0 := by
    have h1 := hE_neg (fun x => radWithout u i x)
    simp_rw [hrad_neg] at h1; rw [E_neg] at h1; linarith
  have hodd3 : E (fun x => radWithout u i x ^ 3) = 0 := by
    have h1 := hE_neg (fun x => radWithout u i x ^ 3)
    have h2 : (fun x => radWithout u i (negCube x) ^ 3) = fun x => -(radWithout u i x ^ 3) :=
      funext fun x => by rw [hrad_neg]; ring
    rw [h2, E_neg] at h1; linarith
  have hexp : (fun x => (radWithout u i x + z) ^ 4) =
      fun x => radWithout u i x ^ 4 + (4 * z) * radWithout u i x ^ 3 +
        (6 * z ^ 2) * radWithout u i x ^ 2 + (4 * z ^ 3) * radWithout u i x + z ^ 4 :=
    funext fun x => by ring
  rw [hexp, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_const, hodd1, hodd3]
  have h2 : E (fun x => radWithout u i x ^ 2) = 1 - u i ^ 2 := by
    unfold radWithout; rw [E_radSum_pow_two, pow_sum_update_zero, hnorm]
  have h4 : E (fun x => radWithout u i x ^ 4) ≤ 3 * (1 - u i ^ 2) ^ 2 := by
    have hle := E_radSum_pow_four_le (Function.update u i 0)
    rw [pow_sum_update_zero, hnorm] at hle
    exact hle
  have hz2 : z ^ 2 ≤ u i ^ 2 := by rw [← sq_abs z, ← sq_abs (u i)]; nlinarith [abs_nonneg z]
  have h1u : 0 ≤ 1 - u i ^ 2 := by
    rw [← hnorm, ← pow_sum_update_zero u i]; exact QStab.HC.pow_sum_two_nonneg _
  rw [h2]
  nlinarith [sq_nonneg (u i ^ 2), sq_nonneg z]

/-- **Lemma 3.2 (1) — Basic Khintchine Cap (Rows 76–82)**:
`E|W| ≤ a₀ (1 + δ² / (2 √(1 - δ²))) ≤ a₀ (1 + δ² / √(1 - δ²))`. -/
theorem khintchine_stein_part1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} {δ : ℝ} (hnorm : pow_sum u 2 = 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hu : ∀ i, |u i| ≤ δ) :
    E (fun x => |radSum u x|) ≤ a0 * (1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2))) := by
  have h := khintchine_stein_master hnorm hδ0 hδ1 hu (le_refl 0) (by norm_num)
    (fun i _ z _ => QStab.HC.E_nonneg_of fun x => steinI_nonneg 3 _)
  convert h using 2; ring

/-- Supporting tangent for `steinI 3` at `1`: for all `x ≥ 0`,
`steinI 3 1 - steinI 4 1 * (x - 1) ≤ steinI 3 x`. -/
lemma steinI_three_tangent_one {x : ℝ} (hx : 0 ≤ x) :
    steinI 3 1 - steinI 4 1 * (x - 1) ≤ steinI 3 x := by
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      t ^ 3 * Real.exp (-1 * t - t ^ 2 / 2) - (x - 1) * (t ^ 4 * Real.exp (-1 * t - t ^ 2 / 2)) ≤
        t ^ 3 * Real.exp (-x * t - t ^ 2 / 2) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hexp : 1 - (x - 1) * t ≤ Real.exp (-(x - 1) * t) := by
      linarith [Real.add_one_le_exp (-(x - 1) * t)]
    have hmul := mul_le_mul_of_nonneg_left hexp (mul_nonneg (pow_nonneg ht0 3) (Real.exp_nonneg (-1 * t - t ^ 2 / 2)))
    have hR : t ^ 3 * Real.exp (-1 * t - t ^ 2 / 2) * Real.exp (-(x - 1) * t) =
        t ^ 3 * Real.exp (-x * t - t ^ 2 / 2) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hL : t ^ 3 * Real.exp (-1 * t - t ^ 2 / 2) * (1 - (x - 1) * t) =
        t ^ 3 * Real.exp (-1 * t - t ^ 2 / 2) - (x - 1) * (t ^ 4 * Real.exp (-1 * t - t ^ 2 / 2)) := by ring
    linarith
  have hi1 := integrableOn_steinI 3 (x := 1) (by norm_num)
  have hi2 := (integrableOn_steinI 4 (x := 1) (by norm_num)).const_mul (x - 1)
  have hi12 : IntegrableOn (fun t : ℝ => t ^ 3 * Real.exp (-1 * t - t ^ 2 / 2) -
      (x - 1) * (t ^ 4 * Real.exp (-1 * t - t ^ 2 / 2))) (Set.Ioi 0) := hi1.sub hi2
  have hi3 := integrableOn_steinI 3 (x := x) (by linarith)
  have hint := setIntegral_mono_on hi12 hi3 measurableSet_Ioi hpt
  rw [integral_sub hi1 hi2, integral_const_mul] at hint
  unfold steinI
  linarith

/-- **Lemma 3.2 (2) — Refined Peano–Stein–Fejér Khintchine Cap (Claim 1 & Rows 83–89)**:
`E|W| ≤ a₀ (1 + (1 / (2 √(1 - δ²)) - 1 / 8) δ²)`. -/
theorem khintchine_stein_part2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} {δ : ℝ} (hnorm : pow_sum u 2 = 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hu : ∀ i, |u i| ≤ δ) :
    E (fun x => |radSum u x|) ≤ a0 * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2) := by
  have h := khintchine_stein_master hnorm hδ0 hδ1 hu (I := 3 / 8) (by norm_num) (by norm_num) (by
    intro i _ z hz
    have htan : E (fun x => steinI 3 1 - steinI 4 1 * (|radWithout u i x + z| - 1)) ≤
        E (fun x => steinI 3 |radWithout u i x + z|) :=
      E_mono fun x => steinI_three_tangent_one (abs_nonneg _)
    have hlin : E (fun x => steinI 3 1 - steinI 4 1 * (|radWithout u i x + z| - 1)) =
        steinI 3 1 - steinI 4 1 * (E (fun x => |radWithout u i x + z|) - 1) := by
      have hrew : (fun x => steinI 3 1 - steinI 4 1 * (|radWithout u i x + z| - 1)) =
          fun x => (steinI 3 1 + steinI 4 1) - steinI 4 1 * |radWithout u i x + z| := funext fun x => by ring
      rw [hrew, E_sub, E_const, E_smul]; ring
    have hE_le1 : E (fun x => |radWithout u i x + z|) ≤ 1 :=
      le_trans (E_abs_radWithout_add_le u i hz) (E_abs_radSum_le_one hnorm)
    have hI4_nn : 0 ≤ steinI 4 1 := steinI_nonneg 4 1
    have hI3_gt : (3 / 8 : ℝ) < steinI 3 1 := steinI_three_one_gt
    nlinarith)
  have heq : (3 / 8 : ℝ) / 3 = 1 / 8 := by norm_num
  rwa [heq] at h

/-- **Minorant moment lower bound** for each of the 5 certified quartic minorants `j : Fin 5`. -/
noncomputable def minorantMomentLB (j : Fin 5) (M δbar2 : ℝ) : ℝ :=
  let m := minorantOfFin j
  ((m.a12 : ℝ) - (m.b12 : ℝ) * M + (m.c12 : ℝ) * (1 - δbar2) - 3 * (m.d12 : ℝ)) / (SteinCert.S12 : ℝ)

lemma E_steinI3_ge_minorantMomentLB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} (hnorm : pow_sum u 2 = 1) (i : ι) {δbar M z : ℝ}
    (hu : |u i| ≤ δbar) (hz : |z| ≤ |u i|)
    (hM : E (fun x => |radSum u x|) ≤ M) (j : Fin 5) :
    minorantMomentLB j M (δbar ^ 2) ≤ E (fun x => steinI 3 |radWithout u i x + z|) := by
  have h1 : E (fun x => minorantEval (minorantOfFin j) |radWithout u i x + z|) ≤
      E (fun x => steinI 3 |radWithout u i x + z|) :=
    E_mono fun x => minorant_le_steinI3 j (abs_nonneg _)
  set m := minorantOfFin j
  have hS12 : (0 : ℝ) < (SteinCert.S12 : ℝ) := S12_pos_real
  have hexp : E (fun x => minorantEval m |radWithout u i x + z|) =
      ((m.a12 : ℝ) - (m.b12 : ℝ) * E (fun x => |radWithout u i x + z|) +
        (m.c12 : ℝ) * E (fun x => (radWithout u i x + z) ^ 2) -
        (m.d12 : ℝ) * E (fun x => (radWithout u i x + z) ^ 4)) / (SteinCert.S12 : ℝ) := by
    have hrew : (fun x => minorantEval m |radWithout u i x + z|) =
        fun x => (1 / (SteinCert.S12 : ℝ)) *
          ((m.a12 : ℝ) - (m.b12 : ℝ) * |radWithout u i x + z| +
            (m.c12 : ℝ) * (radWithout u i x + z) ^ 2 -
            (m.d12 : ℝ) * (radWithout u i x + z) ^ 4) := by
      funext x; unfold minorantEval
      rw [sq_abs, show |radWithout u i x + z| ^ 4 = (radWithout u i x + z) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      ring
    rw [hrew, E_smul, E_sub, E_add, E_sub, E_const, E_smul, E_smul, E_smul]
    ring
  have hE1 : E (fun x => |radWithout u i x + z|) ≤ M :=
    le_trans (E_abs_radWithout_add_le u i hz) hM
  have hE2 : 1 - δbar ^ 2 ≤ E (fun x => (radWithout u i x + z) ^ 2) :=
    E_radWithout_add_sq_ge hnorm i hu
  have hE4 : E (fun x => (radWithout u i x + z) ^ 4) ≤ 3 :=
    E_radWithout_add_pow4_le hnorm i hz
  have hlb : minorantMomentLB j M (δbar ^ 2) ≤ E (fun x => minorantEval m |radWithout u i x + z|) := by
    rw [hexp]; unfold minorantMomentLB
    apply div_le_div_of_nonneg_right _ hS12.le
    have hb : (0 : ℝ) ≤ (m.b12 : ℝ) := Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ (m.c12 : ℝ) := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ (m.d12 : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact le_trans hlb h1

/-- **Certified Stein-kernel bootstrap constant `I_boot`**:
`min (3 / 4) (max (3 / 8) (max_{j : Fin 5} minorantMomentLB j M δbar2))`. -/
noncomputable def steinBootI (M δbar2 : ℝ) : ℝ :=
  min (3 / 4 : ℝ) (max (3 / 8 : ℝ)
    (max (minorantMomentLB 0 M δbar2)
      (max (minorantMomentLB 1 M δbar2)
        (max (minorantMomentLB 2 M δbar2)
          (max (minorantMomentLB 3 M δbar2) (minorantMomentLB 4 M δbar2))))))

/-- **Lemma 3.2 (3) — Certified Stein-Kernel Bootstrap (Rows 90–96)**:
for any `C₀ ≥ 1 / √(1 - δ̄²)` and `δ ≤ δ̄ < 1`, setting
`M := min 1 (κ (1 + (C₀ / 2 - 1 / 8) δ̄²))` and `I := steinBootI M (δ̄²)`,
`E|W| ≤ a₀ (1 + (1 / (2 √(1 - δ²)) - I / 3) δ²)`. -/
theorem khintchine_stein_part3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} {δ δbar C0 : ℝ}
    (hnorm : pow_sum u 2 = 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ δbar) (hδbar1 : δbar < 1)
    (hu : ∀ i, |u i| ≤ δ) (hC0 : 1 / Real.sqrt (1 - δbar ^ 2) ≤ C0) :
    let M := min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * δbar ^ 2))
    let I := steinBootI M (δbar ^ 2)
    E (fun x => |radSum u x|) ≤ a0 * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2) := by
  intro M I
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ_le hδbar1
  -- First show `E|W| ≤ M`.
  have hEW_le_M : E (fun x => |radSum u x|) ≤ M := by
    dsimp [M]
    apply le_min (E_abs_radSum_le_one hnorm)
    have hp2 := khintchine_stein_part2 hnorm hδ0 hδ1 hu
    have hsqrt_mono : Real.sqrt (1 - δbar ^ 2) ≤ Real.sqrt (1 - δ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hinv_le : 1 / Real.sqrt (1 - δ ^ 2) ≤ C0 :=
      le_trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith)) hsqrt_mono) hC0
    have hC0_ge1 : 1 ≤ C0 := by
      have : Real.sqrt (1 - δbar ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
      exact le_trans ((one_le_div (Real.sqrt_pos.mpr (by nlinarith))).mpr this) hC0
    have hcoef_nn : 0 ≤ C0 / 2 - 1 / 8 := by linarith
    have hbrack : 1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2 ≤
        1 + (C0 / 2 - 1 / 8) * δbar ^ 2 := by
      have h1 : 1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8 ≤ C0 / 2 - 1 / 8 := by
        have : 1 / (2 * Real.sqrt (1 - δ ^ 2)) = (1 / Real.sqrt (1 - δ ^ 2)) / 2 := by ring
        linarith
      have h2 : (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2 ≤ (C0 / 2 - 1 / 8) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
      have h3 : (C0 / 2 - 1 / 8) * δ ^ 2 ≤ (C0 / 2 - 1 / 8) * δbar ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hcoef_nn
      linarith
    have hbrack_nn : 0 ≤ 1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2 := by
      have hsqrt_le1 : Real.sqrt (1 - δ ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
      have hinv1 : 1 ≤ 1 / Real.sqrt (1 - δ ^ 2) :=
        (one_le_div (Real.sqrt_pos.mpr (by nlinarith))).mpr hsqrt_le1
      have : 1 / (2 * Real.sqrt (1 - δ ^ 2)) = (1 / Real.sqrt (1 - δ ^ 2)) / 2 := by ring
      nlinarith
    calc E (fun x => |radSum u x|)
        ≤ a0 * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2) := hp2
      _ ≤ kappa * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2) :=
          mul_le_mul_of_nonneg_right a0_le_kappa hbrack_nn
      _ ≤ kappa * (1 + (C0 / 2 - 1 / 8) * δbar ^ 2) :=
          mul_le_mul_of_nonneg_left hbrack (by unfold kappa; positivity)
  have hI0 : 0 ≤ I := by
    dsimp [I, steinBootI]
    exact le_min (by norm_num) (le_trans (by norm_num) (le_max_left _ _))
  have hI34 : I ≤ 3 / 4 := min_le_left _ _
  refine khintchine_stein_master hnorm hδ0 hδ1 hu hI0 hI34 ?_
  intro i _ z hz
  have h38 : (3 / 8 : ℝ) ≤ E (fun x => steinI 3 |radWithout u i x + z|) := by
    have htan : E (fun x => steinI 3 1 - steinI 4 1 * (|radWithout u i x + z| - 1)) ≤
        E (fun x => steinI 3 |radWithout u i x + z|) :=
      E_mono fun x => steinI_three_tangent_one (abs_nonneg _)
    have hlin : E (fun x => steinI 3 1 - steinI 4 1 * (|radWithout u i x + z| - 1)) =
        steinI 3 1 - steinI 4 1 * (E (fun x => |radWithout u i x + z|) - 1) := by
      have hrew : (fun x => steinI 3 1 - steinI 4 1 * (|radWithout u i x + z| - 1)) =
          fun x => (steinI 3 1 + steinI 4 1) - steinI 4 1 * |radWithout u i x + z| := funext fun x => by ring
      rw [hrew, E_sub, E_const, E_smul]; ring
    have hE_le1 : E (fun x => |radWithout u i x + z|) ≤ 1 :=
      le_trans (E_abs_radWithout_add_le u i hz) (E_abs_radSum_le_one hnorm)
    nlinarith [steinI_nonneg 4 1, steinI_three_one_gt]
  have hm : ∀ j : Fin 5, minorantMomentLB j M (δbar ^ 2) ≤ E (fun x => steinI 3 |radWithout u i x + z|) :=
    fun j => E_steinI3_ge_minorantMomentLB hnorm i (le_trans (hu i) hδ_le) hz hEW_le_M j
  dsimp [I, steinBootI]
  exact le_trans (min_le_right _ _)
    (max_le h38 (max_le (hm 0) (max_le (hm 1) (max_le (hm 2) (max_le (hm 3) (hm 4))))))

/-! ## Part 6: `SectionLaw` Khintchine Cap & Tangent-Row Bridge -/

section SectionBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)

/-- The `Option ι` normalized linear weight vector `u(none) = β / √w`, `u(some i) = a_i / √w`. -/
noncomputable def sectionWeights (w : ℝ) : Option ι → ℝ
  | none => S.β / Real.sqrt w
  | some i => S.ai i / Real.sqrt w

lemma pow_sum_sectionWeights {w : ℝ} (hw : w = S.β ^ 2 + S.v) (hw_pos : 0 < w) :
    pow_sum (sectionWeights S w) 2 = 1 := by
  rw [QStab.HC.pow_sum_option]
  dsimp [sectionWeights]
  have h1 : pow_sum (fun i => S.ai i / Real.sqrt w) 2 = S.v / w := by
    unfold pow_sum SectionLaw.v
    simp_rw [div_pow, Real.sq_sqrt hw_pos.le]
    rw [← Finset.sum_div]; rfl
  rw [h1, div_pow, Real.sq_sqrt hw_pos.le, ← add_div, ← hw, div_self hw_pos.ne']

lemma abs_sectionWeights_le {w : ℝ} (hw_pos : 0 < w) (o : Option ι) :
    |sectionWeights S w o| ≤ S.β / Real.sqrt w := by
  have hsq : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  cases o with
  | none => dsimp [sectionWeights]; rw [abs_of_nonneg (div_nonneg S.β_nonneg hsq.le)]
  | some i =>
    dsimp [sectionWeights]
    rw [abs_div, abs_of_pos hsq]
    exact div_le_div_of_nonneg_right (S.hc_fc_le i) hsq.le

/-- Fundamental Khintchine lower bound for a `SectionLaw`:
`w = β² + v ≤ E[|β x₁ + Y|]`. -/
theorem section_w_le_E_abs :
    S.β ^ 2 + S.v ≤ E (fun x : Option ι → Bool => |S.β * sgn (x none) + S.Y (fun i => x (some i))|) := by
  let g : (Option ι → Bool) → ℝ := fun x => S.c (fun i => x (some i)) + sgn (x none) * S.d (fun i => x (some i))
  let L : (Option ι → Bool) → ℝ := fun x => S.β * sgn (x none) + S.Y (fun i => x (some i))
  have hg_le1 : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp [g]
    calc |S.c (fun i => x (some i)) + sgn (x none) * S.d (fun i => x (some i))|
        ≤ |S.c (fun i => x (some i))| + |sgn (x none) * S.d (fun i => x (some i))| := abs_add_le _ _
      _ = |S.c (fun i => x (some i))| + S.d (fun i => x (some i)) := by
          have hd_nn : 0 ≤ S.d (fun i => x (some i)) := by
            rcases S.hd_vals (fun i => x (some i)) with h | h <;> linarith
          rw [abs_mul, show |sgn (x none)| = 1 by cases x none <;> simp [sgn], one_mul, abs_of_nonneg hd_nn]
      _ = 1 := S.abs_c_add_d _
  have hinner : E (fun x => g x * L x) = S.β ^ 2 + S.v := by
    rw [QStab.HC.E_option, QStab.HC.E_half_add]
    have hrew : (fun z : ι → Bool =>
        (g (QStab.HC.ocons true z) * L (QStab.HC.ocons true z) +
         g (QStab.HC.ocons false z) * L (QStab.HC.ocons false z)) / 2) =
        fun z => S.β * S.d z + S.c z * S.Y z := by
      funext z; dsimp [g, L]; simp [sgn]; ring
    rw [hrew, E_add, E_smul, S.E_c_mul_Y]
    unfold SectionLaw.β; ring
  rw [← hinner]
  apply E_mono; intro x
  calc g x * L x ≤ |g x * L x| := le_abs_self _
    _ = |g x| * |L x| := abs_mul _ _
    _ ≤ 1 * |L x| := mul_le_mul_of_nonneg_right (hg_le1 x) (abs_nonneg _)
    _ = |L x| := one_mul _

/-- Normalized `SectionLaw` consequence: if `w = β² + v > 0` and `β² < w`, then `β > 0` and
`√w ≤ E|radSum (sectionWeights S w)|`. -/
lemma section_sqrt_w_le_E_abs_norm {w : ℝ} (hw : w = S.β ^ 2 + S.v) (hw_pos : 0 < w) :
    0 < S.β ∧ Real.sqrt w ≤ E (fun x => |radSum (sectionWeights S w) x|) := by
  have hβ_pos : 0 < S.β := by
    rcases eq_or_lt_of_le S.β_nonneg with h0 | hpos
    · exfalso
      have hai0 : ∀ i, S.ai i = 0 := fun i => by
        have := S.hc_fc_le i; rw [show E S.d = S.β from rfl, ← h0] at this
        exact abs_nonpos_iff.mp this
      have hv0 : S.v = 0 := by unfold SectionLaw.v pow_sum; simp [hai0]
      linarith [show S.β ^ 2 = 0 by rw [← h0]; ring]
    · exact hpos
  refine ⟨hβ_pos, ?_⟩
  have hsq_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hrew : (fun x : Option ι → Bool => |radSum (sectionWeights S w) x|) =
      fun x => (1 / Real.sqrt w) * |S.β * sgn (x none) + S.Y (fun i => x (some i))| := by
    funext x
    have hsum : radSum (sectionWeights S w) x =
        (1 / Real.sqrt w) * (S.β * sgn (x none) + S.Y (fun i => x (some i))) := by
      rw [radSum_option_eq]; dsimp [sectionWeights, SectionLaw.Y]
      unfold radSum
      rw [mul_add, Finset.mul_sum]
      have hsum_eq : ∑ i : ι, S.ai i / Real.sqrt w * sgn (x (some i)) =
          ∑ i : ι, 1 / Real.sqrt w * (S.ai i * sgn (x (some i))) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]; ring
    rw [hsum, abs_mul, abs_of_pos (one_div_pos.mpr hsq_pos)]
  rw [hrew, E_smul]
  have h1 := section_w_le_E_abs S
  rw [← hw] at h1
  calc Real.sqrt w = (1 / Real.sqrt w) * w := by
        rw [one_div_mul_eq_div, eq_div_iff hsq_pos.ne', Real.mul_self_sqrt hw_pos.le]
    _ ≤ (1 / Real.sqrt w) * E (fun x => |S.β * sgn (x none) + S.Y (fun i => x (some i))|) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Unconditional Khintchine bound for `SectionLaw`** (used by `island_khintchine` exclusion):
if `w = β² + v > β²`, then `√w ≤ a₀ * (1 + β² / (2 √(w (w - β²)))) ≤ κ * (1 + β² / √(w (w - β²)))`. -/
theorem section_khintchine_island {w : ℝ} (hw : w = S.β ^ 2 + S.v) (hβw : S.β ^ 2 < w) :
    Real.sqrt w ≤ kappa * (1 + S.β ^ 2 / Real.sqrt (w * (w - S.β ^ 2))) := by
  have hw_pos : 0 < w := lt_of_le_of_lt (sq_nonneg _) hβw
  obtain ⟨hβ_pos, hlb⟩ := section_sqrt_w_le_E_abs_norm S hw hw_pos
  set δ : ℝ := S.β / Real.sqrt w
  have hsq_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hδ0 : 0 < δ := div_pos hβ_pos hsq_pos
  have hδ1 : δ < 1 := by
    dsimp [δ]; rw [div_lt_one hsq_pos]
    rw [← Real.sqrt_sq S.β_nonneg]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hβw
  have hp1 := khintchine_stein_part1 (pow_sum_sectionWeights S hw hw_pos) hδ0 hδ1
    (abs_sectionWeights_le S hw_pos)
  have hden : Real.sqrt (w * (w - S.β ^ 2)) = w * Real.sqrt (1 - δ ^ 2) := by
    have h1 : 1 - δ ^ 2 = (w - S.β ^ 2) / w := by
      dsimp [δ]; rw [div_pow, Real.sq_sqrt hw_pos.le]; field_simp [hw_pos.ne']
    rw [h1, Real.sqrt_div (by linarith), Real.sqrt_mul hw_pos.le]
    have hws := Real.mul_self_sqrt hw_pos.le
    rw [mul_div_assoc', eq_div_iff hsq_pos.ne', mul_comm (Real.sqrt w), mul_assoc, hws, mul_comm]
  have hfrac : δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2)) ≤ S.β ^ 2 / Real.sqrt (w * (w - S.β ^ 2)) := by
    rw [hden]
    have hδ2 : δ ^ 2 = S.β ^ 2 / w := by dsimp [δ]; rw [div_pow, Real.sq_sqrt hw_pos.le]
    have hrew : δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2)) =
        (1 / 2) * (S.β ^ 2 / (w * Real.sqrt (1 - δ ^ 2))) := by rw [hδ2]; ring
    rw [hrew]
    have hnn : 0 ≤ S.β ^ 2 / (w * Real.sqrt (1 - δ ^ 2)) := by positivity
    linarith
  have hnn : 0 ≤ 1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2)) := by positivity
  calc Real.sqrt w ≤ a0 * (1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2))) := le_trans hlb hp1
    _ ≤ kappa * (1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2))) :=
        mul_le_mul_of_nonneg_right a0_le_kappa hnn
    _ ≤ kappa * (1 + S.β ^ 2 / Real.sqrt (w * (w - S.β ^ 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by unfold kappa; positivity)

/-- Unified `w^{3/2} ≤ κ w + C β²` bound for all 3 Khintchine families on a box with
`w ≥ w_min > B_hi²`, `β ≤ B_hi`, `δ̄² = B_hi² / w_min`, `C₀ ≥ 1 / √(1 - δ̄²)`:
1. Basic (`C = C₀`),
2. Refined (`C = κ (C₀ / 2 - 1 / 8)`),
3. Stein97 (`C = κ (C₀ / 2 - I / 3)`). -/
theorem section_w_pow32_basic {B_hi w_min C0 : ℝ}
    (hβ_hi : S.β ≤ B_hi) (hw_min : w_min ≤ S.β ^ 2 + S.v) (hdom : B_hi ^ 2 < w_min)
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / w_min) ≤ C0) :
    let w := S.β ^ 2 + S.v
    w * Real.sqrt w ≤ kappa * w + C0 * S.β ^ 2 := by
  intro w
  have hw_pos : 0 < w := lt_of_le_of_lt (sq_nonneg _) (lt_of_lt_of_le hdom hw_min)
  have hwm_pos : 0 < w_min := lt_of_le_of_lt (sq_nonneg _) hdom
  obtain ⟨hβ_pos, hlb⟩ := section_sqrt_w_le_E_abs_norm S rfl hw_pos
  set δ : ℝ := S.β / Real.sqrt w
  set δbar : ℝ := B_hi / Real.sqrt w_min
  have hB_pos : 0 < B_hi := lt_of_lt_of_le hβ_pos hβ_hi
  have hδ0 : 0 < δ := div_pos hβ_pos (Real.sqrt_pos.mpr hw_pos)
  have hδ_le : δ ≤ δbar :=
    div_le_div₀ hB_pos.le hβ_hi (Real.sqrt_pos.mpr hwm_pos) (Real.sqrt_le_sqrt hw_min)
  have hδbar2 : δbar ^ 2 = B_hi ^ 2 / w_min := by
    dsimp [δbar]; rw [div_pow, Real.sq_sqrt hwm_pos.le]
  have hδbar1 : δbar < 1 := by
    dsimp [δbar]; rw [div_lt_one (Real.sqrt_pos.mpr hwm_pos), ← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdom
  have hp1 := khintchine_stein_part1 (pow_sum_sectionWeights S rfl hw_pos) hδ0 (lt_of_le_of_lt hδ_le hδbar1)
    (abs_sectionWeights_le S hw_pos)
  have hsqrt_le : Real.sqrt (1 - δbar ^ 2) ≤ Real.sqrt (1 - δ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hinv_le : 1 / Real.sqrt (1 - δ ^ 2) ≤ C0 := by
    rw [← hδbar2] at hC0
    exact le_trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith)) hsqrt_le) hC0
  have hstep : Real.sqrt w ≤ kappa + C0 * δ ^ 2 := by
    have ha0_le1 : a0 ≤ 1 := le_trans a0_le_kappa (by unfold kappa; norm_num)
    have h1 : a0 * (1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2))) =
        a0 + a0 * (1 / (2 * Real.sqrt (1 - δ ^ 2))) * δ ^ 2 := by ring
    have h2 : a0 * (1 / (2 * Real.sqrt (1 - δ ^ 2))) ≤ C0 := by
      have hhalf : 1 / (2 * Real.sqrt (1 - δ ^ 2)) ≤ 1 / Real.sqrt (1 - δ ^ 2) := by
        have hp : 0 < Real.sqrt (1 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
        rw [div_le_div_iff₀ (by positivity) hp]; linarith
      have hnn : 0 ≤ 1 / (2 * Real.sqrt (1 - δ ^ 2)) := by positivity
      nlinarith [a0_pos]
    calc Real.sqrt w ≤ a0 * (1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2))) := le_trans hlb hp1
      _ = a0 + a0 * (1 / (2 * Real.sqrt (1 - δ ^ 2))) * δ ^ 2 := h1
      _ ≤ kappa + C0 * δ ^ 2 := by nlinarith [a0_le_kappa, sq_nonneg δ]
  have hδ2 : δ ^ 2 = S.β ^ 2 / w := by dsimp [δ]; rw [div_pow, Real.sq_sqrt hw_pos.le]
  rw [hδ2] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hw_pos.le
  have hcancel : w * (kappa + C0 * (S.β ^ 2 / w)) = kappa * w + C0 * S.β ^ 2 := by
    field_simp [hw_pos.ne']
  linarith

theorem section_w_pow32_refined {B_hi w_min C0 : ℝ}
    (hβ_hi : S.β ≤ B_hi) (hw_min : w_min ≤ S.β ^ 2 + S.v) (hdom : B_hi ^ 2 < w_min)
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / w_min) ≤ C0) :
    let w := S.β ^ 2 + S.v
    w * Real.sqrt w ≤ kappa * w + (kappa * (C0 / 2 - 1 / 8)) * S.β ^ 2 := by
  intro w
  have hw_pos : 0 < w := lt_of_le_of_lt (sq_nonneg _) (lt_of_lt_of_le hdom hw_min)
  have hwm_pos : 0 < w_min := lt_of_le_of_lt (sq_nonneg _) hdom
  obtain ⟨hβ_pos, hlb⟩ := section_sqrt_w_le_E_abs_norm S rfl hw_pos
  set δ : ℝ := S.β / Real.sqrt w
  set δbar : ℝ := B_hi / Real.sqrt w_min
  have hB_pos : 0 < B_hi := lt_of_lt_of_le hβ_pos hβ_hi
  have hδ0 : 0 < δ := div_pos hβ_pos (Real.sqrt_pos.mpr hw_pos)
  have hδ_le : δ ≤ δbar :=
    div_le_div₀ hB_pos.le hβ_hi (Real.sqrt_pos.mpr hwm_pos) (Real.sqrt_le_sqrt hw_min)
  have hδbar2 : δbar ^ 2 = B_hi ^ 2 / w_min := by
    dsimp [δbar]; rw [div_pow, Real.sq_sqrt hwm_pos.le]
  have hδbar1 : δbar < 1 := by
    dsimp [δbar]; rw [div_lt_one (Real.sqrt_pos.mpr hwm_pos), ← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdom
  have hp2 := khintchine_stein_part2 (pow_sum_sectionWeights S rfl hw_pos) hδ0 (lt_of_le_of_lt hδ_le hδbar1)
    (abs_sectionWeights_le S hw_pos)
  have hinv_le : 1 / Real.sqrt (1 - δ ^ 2) ≤ C0 := by
    rw [← hδbar2] at hC0
    exact le_trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith))
      (Real.sqrt_le_sqrt (by nlinarith))) hC0
  have hstep : Real.sqrt w ≤ kappa * (1 + (C0 / 2 - 1 / 8) * δ ^ 2) := by
    have h1 : 1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8 ≤ C0 / 2 - 1 / 8 := by
      have : 1 / (2 * Real.sqrt (1 - δ ^ 2)) = (1 / Real.sqrt (1 - δ ^ 2)) / 2 := by ring
      linarith
    have hnn : 0 ≤ 1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2 := by
      have : Real.sqrt (1 - δ ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
      have hinv1 : 1 ≤ 1 / Real.sqrt (1 - δ ^ 2) :=
        (one_le_div (Real.sqrt_pos.mpr (by nlinarith))).mpr this
      have : 1 / (2 * Real.sqrt (1 - δ ^ 2)) = (1 / Real.sqrt (1 - δ ^ 2)) / 2 := by ring
      nlinarith
    calc Real.sqrt w ≤ a0 * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2) := le_trans hlb hp2
      _ ≤ kappa * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2) :=
          mul_le_mul_of_nonneg_right a0_le_kappa hnn
      _ ≤ kappa * (1 + (C0 / 2 - 1 / 8) * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg δ]) (by unfold kappa; positivity)
  have hδ2 : δ ^ 2 = S.β ^ 2 / w := by dsimp [δ]; rw [div_pow, Real.sq_sqrt hw_pos.le]
  rw [hδ2] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hw_pos.le
  have hcancel : w * (kappa * (1 + (C0 / 2 - 1 / 8) * (S.β ^ 2 / w))) =
      kappa * w + (kappa * (C0 / 2 - 1 / 8)) * S.β ^ 2 := by field_simp [hw_pos.ne']
  linarith

theorem section_w_pow32_stein97 {B_hi w_min C0 : ℝ}
    (hβ_hi : S.β ≤ B_hi) (hw_min : w_min ≤ S.β ^ 2 + S.v) (hdom : B_hi ^ 2 < w_min)
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / w_min) ≤ C0) :
    let w := S.β ^ 2 + S.v
    let δbar2 := B_hi ^ 2 / w_min
    let M := min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * δbar2))
    let I := steinBootI M δbar2
    w * Real.sqrt w ≤ kappa * w + (kappa * (C0 / 2 - I / 3)) * S.β ^ 2 := by
  intro w δbar2 M I
  have hw_pos : 0 < w := lt_of_le_of_lt (sq_nonneg _) (lt_of_lt_of_le hdom hw_min)
  have hwm_pos : 0 < w_min := lt_of_le_of_lt (sq_nonneg _) hdom
  obtain ⟨hβ_pos, hlb⟩ := section_sqrt_w_le_E_abs_norm S rfl hw_pos
  set δ : ℝ := S.β / Real.sqrt w
  set δbar : ℝ := B_hi / Real.sqrt w_min
  have hB_pos : 0 < B_hi := lt_of_lt_of_le hβ_pos hβ_hi
  have hδ0 : 0 < δ := div_pos hβ_pos (Real.sqrt_pos.mpr hw_pos)
  have hδ_le : δ ≤ δbar :=
    div_le_div₀ hB_pos.le hβ_hi (Real.sqrt_pos.mpr hwm_pos) (Real.sqrt_le_sqrt hw_min)
  have hδbar2_eq : δbar ^ 2 = δbar2 := by
    dsimp [δbar, δbar2]; rw [div_pow, Real.sq_sqrt hwm_pos.le]
  have hδbar1 : δbar < 1 := by
    dsimp [δbar]; rw [div_lt_one (Real.sqrt_pos.mpr hwm_pos), ← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdom
  have hC0' : 1 / Real.sqrt (1 - δbar ^ 2) ≤ C0 := by rw [hδbar2_eq]; exact hC0
  have hp3 := khintchine_stein_part3 (C0 := C0) (pow_sum_sectionWeights S rfl hw_pos) hδ0 hδ_le hδbar1
    (abs_sectionWeights_le S hw_pos) hC0'
  rw [hδbar2_eq] at hp3
  have hinv_le : 1 / Real.sqrt (1 - δ ^ 2) ≤ C0 :=
    le_trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith))
      (Real.sqrt_le_sqrt (by nlinarith))) hC0'
  have hstep : Real.sqrt w ≤ kappa * (1 + (C0 / 2 - I / 3) * δ ^ 2) := by
    have h1 : 1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3 ≤ C0 / 2 - I / 3 := by
      have : 1 / (2 * Real.sqrt (1 - δ ^ 2)) = (1 / Real.sqrt (1 - δ ^ 2)) / 2 := by ring
      linarith
    have hnn : 0 ≤ 1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2 := by
      have hI34 : I ≤ 3 / 4 := min_le_left _ _
      have : Real.sqrt (1 - δ ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
      have hinv1 : 1 ≤ 1 / Real.sqrt (1 - δ ^ 2) :=
        (one_le_div (Real.sqrt_pos.mpr (by nlinarith))).mpr this
      have : 1 / (2 * Real.sqrt (1 - δ ^ 2)) = (1 / Real.sqrt (1 - δ ^ 2)) / 2 := by ring
      nlinarith
    calc Real.sqrt w ≤ a0 * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2) := le_trans hlb hp3
      _ ≤ kappa * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2) :=
          mul_le_mul_of_nonneg_right a0_le_kappa hnn
      _ ≤ kappa * (1 + (C0 / 2 - I / 3) * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg δ]) (by unfold kappa; positivity)
  have hδ2 : δ ^ 2 = S.β ^ 2 / w := by dsimp [δ]; rw [div_pow, Real.sq_sqrt hw_pos.le]
  rw [hδ2] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hw_pos.le
  have hcancel : w * (kappa * (1 + (C0 / 2 - I / 3) * (S.β ^ 2 / w))) =
      kappa * w + (kappa * (C0 / 2 - I / 3)) * S.β ^ 2 := by field_simp [hw_pos.ne']
  linarith

/-- Supporting tangent of `w^{3/2}` at `s ≥ 0`: `(3/2) s w - s³ / 2 ≤ w √w` for all `w ≥ 0`. -/
lemma tangent_pow32_le {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) :
    (3 / 2 : ℝ) * s * w - s ^ 3 / 2 ≤ w * Real.sqrt w := by
  set u := Real.sqrt w
  have hu : 0 ≤ u := Real.sqrt_nonneg w
  have hu2 : u ^ 2 = w := Real.sq_sqrt hw
  rw [← hu2]
  have hfact : u ^ 2 * u - ((3 / 2 : ℝ) * s * u ^ 2 - s ^ 3 / 2) =
      (u - s) ^ 2 * (2 * u + s) / 2 := by ring
  have hnn : 0 ≤ (u - s) ^ 2 * (2 * u + s) / 2 := by positivity
  linarith

/-- Unified tangent linearization of `w √w ≤ κ w + C β²` at any `s ≥ 0` on `[B_lo, B_hi]`:
writing `A = (3/2) s - κ` and `D = A - C`:
- Raw quadratic form: `A v + D β² ≤ s³ / 2`.
- Linearized on `[B_lo, B_hi]` (`B_m = (B_lo + B_hi) / 2`):
  - if `D < 0`: `A v + D (B_lo + B_hi) β ≤ s³ / 2 + D B_lo B_hi`,
  - if `0 ≤ D`: `A v + D (2 B_m) β ≤ s³ / 2 + D B_m²`. -/
theorem khintchine_tangent_quad {β v C s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hcap : (β ^ 2 + v) * Real.sqrt (β ^ 2 + v) ≤ kappa * (β ^ 2 + v) + C * β ^ 2) :
    ((3 / 2 : ℝ) * s - kappa) * v + ((3 / 2 : ℝ) * s - kappa - C) * β ^ 2 ≤ s ^ 3 / 2 := by
  have htan := tangent_pow32_le (w := β ^ 2 + v) (by positivity) hs
  linarith

theorem khintchine_tangent_linear {β v B_lo B_hi C s : ℝ}
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hlo : B_lo ≤ β) (hhi : β ≤ B_hi)
    (hcap : (β ^ 2 + v) * Real.sqrt (β ^ 2 + v) ≤ kappa * (β ^ 2 + v) + C * β ^ 2) :
    let A := (3 / 2 : ℝ) * s - kappa
    let D := A - C
    let Bm := (B_lo + B_hi) / 2
    if D < 0 then
      A * v + D * (B_lo + B_hi) * β ≤ s ^ 3 / 2 + D * B_lo * B_hi
    else
      A * v + D * (2 * Bm) * β ≤ s ^ 3 / 2 + D * Bm ^ 2 := by
  intro A D Bm
  have hq : A * v + D * β ^ 2 ≤ s ^ 3 / 2 := khintchine_tangent_quad hv hs hcap
  split_ifs with hD
  · have hsec : β ^ 2 ≤ (B_lo + B_hi) * β - B_lo * B_hi := by nlinarith
    nlinarith
  · push Not at hD
    have htan : 2 * Bm * β - Bm ^ 2 ≤ β ^ 2 := by nlinarith [sq_nonneg (β - Bm)]
    nlinarith

end SectionBridge

end YuQ9.Base97.Stein


