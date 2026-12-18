-- Prove2me | Definitions.hex_b4.hex_01.Def_YuQ9_Fourier_S4Lagrange
-- name    : YuQ9_Fourier_S4Lagrange
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:58:19.208644+00:00
-- url     : https://prove2.me/theorems/b401cfb2-24ba-574b-8e9d-8797d44c0663
-- title:
--   YuQ9.Fourier.S4Lagrange: verbatim lift of upstream YuQ9/Fourier/S4Lagrange.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Fourier/S4Lagrange.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 31 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1321-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_25.hex_06.Def_YuHalf_Cert_Data_C2_B4_Base
import Definitions.hex_92.hex_57.Def_YuQ9_Fourier_BodyAux
import Definitions.hex_07.hex_86.Def_YuQ9_Fourier_GaussianAux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Fourier.S4Lagrange`: Mode 4 — 2-Point Gaussian-Averaged NP + `S₄`-Lagrange Duality (Theorem 4.3)

Formalizes Subsection 4.3 (Theorem 4.3, `w1d_tilt = 4`) of `refs/yu_q9_end_to_end_proof.tex`:

1. **Part (1) — Audited `1/5` Exponential Body Lemma & Product Telescoping (`s4_body_telescoping`)**:
   On `t ∈ [0, π/(2 δ)]`:
   `0 ≤ e^{-t²/2} - ∏ cos(uⱼ t) ≤ (1/12) S t⁴ exp(-((1 - (3/5) δ²) / 2) t²)`.
2. **Part (2) — `S₄`-Lagrange Weak Duality & Global Strict Convexity of `ψ_k`**:
   - Weak duality (`s4_lagrange_weak_duality_two_mult`, `s4_lagrange_prod_cos_le`):
     `∏ |cos(uⱼ t)| ≤ min(1, exp(λ S + H))`.
   - Global strict convexity `ψ_k''(x) > 0` on ALL of `(0, ∞)` (`psi_k_deriv2_pos`,
     `strictConvexOn_psi_k`, `psi_k_tangent_le`), proved via the exact quadratic completion
     `(9/4)(u - 5/3)² + 37/2 > 0` for `u > 3/2`.
   - Panel supremum bound (`sup_lagrange_panel_le`) covering `k = 0`, all active left half-lobes,
     and all right half-lobes.
3. **Part (3) — 2-Point Gaussian-Averaged NP Functional `Φ_{μ,Δ,τ}` & Exact `F_cap(S)` Bound**:
   - Pointwise NP `h w ≤ M |h| + (w - M)_+ + (-w - M)_+` and Gaussian expectation `E[h W] ≤ p μ + E[Φ_{μ,Δ,τ}(W)]`.
   - Exact Fourier representation (`E_Phi2pt_sub_gauss`) and closed-form Gaussian term (`gaussExpect_Phi2pt`).
   - Exact zero-float `F_cap(S)` bound (`s4_lagrange_Fcap_bound`) with `M_1`, `M_body`, `w_j`,
     `κ_j^{abs}`, `κ_j^+`, `c_j`, `H_j`, `I_exp^{tot}`.
4. **Convex Majorant `F̃(S)` Secant Inversion, Minority-Fiber Factor-of-2 Cancellation, and `x̃_V` Absorption**:
   - `F_cap_monotone`, `s4_box_exclusion`, `F_tilde`, `convexOn_F_tilde`, `secant_inversion_sound`
     (including the explicit endpoint post-check).
   - `minority_fiber_factor2_cancel_pos` / `minority_fiber_factor2_cancel_neg`.
   - `xV_shift_absorption`: `S₄(F₊) + S₄(F₋) ≤ 2 B_+² V_- + c_oth x̃_V`.
-/

namespace YuQ9.Fourier

open MeasureTheory Set Filter Finset QStab QStab.HC YuHalf.Cert
open scoped Topology

/-! ## 1. Part (1): Exponential Body Telescoping Bound -/

/-- **Theorem 4.3, Part (1):** for `u : ι → ℝ` with `∑ uⱼ² = 1`, `max |uⱼ| ≤ δ`, `δ > 0`,
and `t ∈ [0, π/(2 δ)]`:
`0 ≤ exp(-t²/2) - ∏ cos(uⱼ t) ≤ (1/12) (∑ uⱼ⁴) t⁴ exp(-((1 - (3/5) δ²) / 2) t²)`. -/
theorem s4_body_telescoping {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {δ t : ℝ} (hδ : 0 < δ)
    (hnorm : ∑ j : ι, u j ^ 2 = 1) (hcap : ∀ j, |u j| ≤ δ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / (2 * δ)) :
    0 ≤ Real.exp (-(t ^ 2) / 2) - ∏ j : ι, Real.cos (u j * t) ∧
    Real.exp (-(t ^ 2) / 2) - ∏ j : ι, Real.cos (u j * t) ≤
      (1 / 12 : ℝ) * (∑ j : ι, u j ^ 4) * t ^ 4 *
        Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2) / 2) * t ^ 2) := by
  have hut : ∀ j : ι, |u j * t| ≤ Real.pi / 2 := fun j => by
    rw [abs_mul, abs_of_nonneg ht0]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp ht1
    have h2 : |u j| * t ≤ δ * t := mul_le_mul_of_nonneg_right (hcap j) ht0
    linarith
  let a : ι → ℝ := fun j => Real.exp (-(u j ^ 2 * t ^ 2) / 2)
  let b : ι → ℝ := fun j => Real.cos (u j * t)
  have hprod_a : ∏ j : ι, a j = Real.exp (-(t ^ 2) / 2) := by
    dsimp only [a]; rw [← Real.exp_sum]; congr 1
    have hsum : ∑ j : ι, -(u j ^ 2 * t ^ 2) / 2 = (∑ j : ι, u j ^ 2) * (-(t ^ 2) / 2) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hnorm, one_mul]
  have hb0 : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ b j := fun j _ => (cos_le_exp_neg_sq_div_two (hut j)).1
  have hba : ∀ j ∈ (Finset.univ : Finset ι), b j ≤ a j := fun j _ => by
    have h := (cos_le_exp_neg_sq_div_two (hut j)).2
    dsimp only [a, b]; rwa [mul_pow] at h
  obtain ⟨hnn, htele⟩ := prod_sub_prod_le_sum Finset.univ a b hb0 hba
  rw [hprod_a] at hnn htele
  refine ⟨hnn, htele.trans ?_⟩
  have hsum_le : ∑ j : ι, (∏ i ∈ Finset.univ.erase j, a i) * (a j - b j) ≤
      ∑ j : ι, (1 / 12 : ℝ) * u j ^ 4 * t ^ 4 *
        Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2) / 2) * t ^ 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have herase : ∏ i ∈ Finset.univ.erase j, a i = Real.exp (-((1 - u j ^ 2) * t ^ 2) / 2) := by
      dsimp only [a]; rw [← Real.exp_sum]; congr 1
      have hadd := Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ j)
      have hrem : ∑ i ∈ Finset.univ.erase j, u i ^ 2 = 1 - u j ^ 2 := by linarith
      have hmul : ∑ i ∈ Finset.univ.erase j, -(u i ^ 2 * t ^ 2) / 2 =
          (∑ i ∈ Finset.univ.erase j, u i ^ 2) * (-(t ^ 2) / 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hmul, hrem]; ring
    have hdiff : a j - b j ≤ (1 / 12 : ℝ) * u j ^ 4 * t ^ 4 * Real.exp (-(u j ^ 2 * t ^ 2) / 5) := by
      have h := (body_exp_bound (hut j)).2
      dsimp only [a, b]
      have hp2 : (u j * t) ^ 2 = u j ^ 2 * t ^ 2 := by ring
      have hp4 : (u j * t) ^ 4 = u j ^ 4 * t ^ 4 := by ring
      rw [hp2, hp4] at h; linarith
    have hu2_le : u j ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (u j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap j) 2
    rw [herase]
    calc Real.exp (-((1 - u j ^ 2) * t ^ 2) / 2) * (a j - b j)
        ≤ Real.exp (-((1 - u j ^ 2) * t ^ 2) / 2) *
            ((1 / 12 : ℝ) * u j ^ 4 * t ^ 4 * Real.exp (-(u j ^ 2 * t ^ 2) / 5)) :=
          mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ = (1 / 12 : ℝ) * u j ^ 4 * t ^ 4 * Real.exp (-((1 - (3 / 5 : ℝ) * u j ^ 2) / 2) * t ^ 2) := by
          have he : Real.exp (-((1 - u j ^ 2) * t ^ 2) / 2) * Real.exp (-(u j ^ 2 * t ^ 2) / 5) =
              Real.exp (-((1 - (3 / 5 : ℝ) * u j ^ 2) / 2) * t ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-((1 - u j ^ 2) * t ^ 2) / 2) *
                ((1 / 12 : ℝ) * u j ^ 4 * t ^ 4 * Real.exp (-(u j ^ 2 * t ^ 2) / 5))
              = (1 / 12 : ℝ) * u j ^ 4 * t ^ 4 *
                  (Real.exp (-((1 - u j ^ 2) * t ^ 2) / 2) * Real.exp (-(u j ^ 2 * t ^ 2) / 5)) := by ring
            _ = _ := by rw [he]
      _ ≤ (1 / 12 : ℝ) * u j ^ 4 * t ^ 4 * Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2) / 2) * t ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [sq_nonneg t]
  refine hsum_le.trans_eq ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-! ## 2. Part (2): `S₄`-Lagrange Weak Duality & Global Strict Convexity of `ψ_k` -/

/-- Explicit 2-multiplier Lagrange weak duality:
`sup_{∑ wⱼ = 1, ∑ wⱼ² = S} ∑ wⱼ φ(wⱼ) ≤ lam₂ + lam₄ S` whenever `φ(w) ≤ lam₂ + lam₄ w`. -/
theorem s4_lagrange_weak_duality_two_mult {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (φ : ℝ → ℝ) {S lam2 lam4 : ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hsum1 : ∑ j : ι, w j = 1) (hsum2 : ∑ j : ι, w j ^ 2 = S)
    (hdom : ∀ j, 0 < w j → φ (w j) ≤ lam2 + lam4 * w j) :
    ∑ j : ι, w j * φ (w j) ≤ lam2 + lam4 * S := by
  calc ∑ j : ι, w j * φ (w j)
      ≤ ∑ j : ι, (lam2 * w j + lam4 * w j ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases eq_or_lt_of_le (hw0 j) with hj0 | hjpos
        · rw [← hj0]; simp
        · have h := mul_le_mul_of_nonneg_left (hdom j hjpos) (hw0 j)
          linarith [show w j * (lam2 + lam4 * w j) = lam2 * w j + lam4 * w j ^ 2 by ring]
    _ = lam2 * (∑ j : ι, w j) + lam4 * (∑ j : ι, w j ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = lam2 + lam4 * S := by rw [hsum1, hsum2, mul_one]

/-- **`S₄`-Lagrange Dual Cosine-Tail Bound (Theorem 4.3, Part (2)):**
for any `t`, `λ ≥ 0`, and `H` bounding `log|cos(√w t)| / w - λ w ≤ H` on `w ∈ (0, δ²]`:
`∏ |cos(uⱼ t)| ≤ min(1, exp(λ S + H))`. -/
theorem s4_lagrange_prod_cos_le {ι : Type*} [Fintype ι]
    (u : ι → ℝ) {δ S t lam H : ℝ}
    (hnorm : ∑ j : ι, u j ^ 2 = 1) (hS : ∑ j : ι, u j ^ 4 = S)
    (hcap : ∀ j, |u j| ≤ δ)
    (hH : ∀ w, 0 < w → w ≤ δ ^ 2 → Real.cos (Real.sqrt w * t) ≠ 0 →
      Real.log |Real.cos (Real.sqrt w * t)| / w - lam * w ≤ H) :
    ∏ j : ι, |Real.cos (u j * t)| ≤ min 1 (Real.exp (lam * S + H)) := by
  refine le_min ?_ ?_
  · calc ∏ j : ι, |Real.cos (u j * t)|
        ≤ ∏ _j : ι, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
      _ = 1 := Finset.prod_const_one
  · by_cases hzero : ∃ j : ι, Real.cos (u j * t) = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      have hp0 : ∏ j : ι, |Real.cos (u j * t)| = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, abs_zero])
      rw [hp0]; exact (Real.exp_pos _).le
    · push Not at hzero
      have hpos : ∀ j : ι, 0 < |Real.cos (u j * t)| := fun j => abs_pos.mpr (hzero j)
      have hlog_le : ∑ j : ι, Real.log |Real.cos (u j * t)| ≤ H + lam * S := by
        have hsum_w2 : ∑ j : ι, (u j ^ 2) ^ 2 = S := by
          rw [← hS]; exact Finset.sum_congr rfl fun j _ => by ring
        have hwd := s4_lagrange_weak_duality_two_mult (fun j => u j ^ 2)
          (fun w => if w = 0 then 0 else Real.log |Real.cos (Real.sqrt w * t)| / w)
          (fun _ => sq_nonneg _) hnorm hsum_w2 (lam2 := H) (lam4 := lam) (fun j hj => by
            rw [if_neg hj.ne']
            have hle : u j ^ 2 ≤ δ ^ 2 := by
              rw [← sq_abs (u j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap j) 2
            have hcos_eq : Real.cos (Real.sqrt (u j ^ 2) * t) = Real.cos (u j * t) := by
              rw [Real.sqrt_sq_eq_abs]
              rcases le_total 0 (u j) with h | h
              · rw [abs_of_nonneg h]
              · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
            have hcne : Real.cos (Real.sqrt (u j ^ 2) * t) ≠ 0 := by rw [hcos_eq]; exact hzero j
            linarith [hH (u j ^ 2) hj hle hcne])
        have hlhs : ∑ j : ι, u j ^ 2 * (if u j ^ 2 = 0 then 0 else
            Real.log |Real.cos (Real.sqrt (u j ^ 2) * t)| / u j ^ 2) =
            ∑ j : ι, Real.log |Real.cos (u j * t)| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : u j ^ 2 = 0
          · have hu0 : u j = 0 := sq_eq_zero_iff.mp hj
            simp [hu0]
          · rw [if_neg hj, mul_div_cancel₀ _ hj, Real.sqrt_sq_eq_abs]
            rcases le_total 0 (u j) with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
        rwa [hlhs] at hwd
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_sum] at hexp
      have hL : ∏ j : ι, Real.exp (Real.log |Real.cos (u j * t)|) = ∏ j : ι, |Real.cos (u j * t)| :=
        Finset.prod_congr rfl fun j _ => Real.exp_log (hpos j)
      rw [hL, add_comm] at hexp
      exact hexp

/-- Strict convex lobe lower potential `ψ_k(x)` (Theorem 4.3, eq. (1944)). -/
noncomputable def psi_k (t_a t_b lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (t_a ^ 2 / 2) * ((k : ℝ) * Real.pi / x - 1) ^ 2 +
    (t_a ^ 2 / 12) * (((k : ℝ) * Real.pi - x) ^ 2 / x) ^ 2 +
    (lam / t_b ^ 2) * x ^ 2

/-- First derivative `ψ_k'(x)` for `x > 0`. -/
noncomputable def psi_k_deriv (t_a t_b lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  let A := (k : ℝ) * Real.pi;
  (-(t_a ^ 2)) * (A / x - 1) * (A / x ^ 2) +
    (t_a ^ 2 / 6) * (A ^ 2 / x - 2 * A + x) * (1 - A ^ 2 / x ^ 2) +
    2 * (lam / t_b ^ 2) * x

/-- Second derivative `ψ_k''(x)` (eq. (2055)). -/
noncomputable def psi_k_deriv2 (t_a t_b lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  let A := (k : ℝ) * Real.pi;
  let u := x / A;
  (t_a ^ 2 * A ^ 2 / (6 * x ^ 4)) * (18 - 12 * u + A ^ 2 * (u - 1) ^ 2 * (u ^ 2 + 2 * u + 3)) +
    2 * lam / t_b ^ 2

lemma hasDerivAt_psi_k (t_a t_b lam : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (psi_k t_a t_b lam k) (psi_k_deriv t_a t_b lam k x) x := by
  set A := (k : ℝ) * Real.pi
  have h1 : HasDerivAt (fun y : ℝ => A / y - 1) (-(A / x ^ 2)) x := by
    have := ((hasDerivAt_inv hx).const_mul A).sub_const 1
    refine this.congr_deriv ?_; field_simp [hx]
  have hterm1 : HasDerivAt (fun y : ℝ => (t_a ^ 2 / 2) * (A / y - 1) ^ 2)
      (-(t_a ^ 2) * (A / x - 1) * (A / x ^ 2)) x := by
    have := (h1.pow 2).const_mul (t_a ^ 2 / 2)
    refine this.congr_deriv ?_; ring
  have h2 : HasDerivAt (fun y : ℝ => (A - y) ^ 2 / y) (1 - A ^ 2 / x ^ 2) x := by
    have hinv : HasDerivAt (fun y : ℝ => A ^ 2 * y⁻¹ - 2 * A + y) (-(A ^ 2 / x ^ 2) + 1) x := by
      have ha := ((hasDerivAt_inv hx).const_mul (A ^ 2)).sub_const (2 * A)
      refine (ha.add (hasDerivAt_id x)).congr_deriv ?_; field_simp [hx]
    have hfn : ∀ᶠ y in 𝓝 x, (A - y) ^ 2 / y = A ^ 2 * y⁻¹ - 2 * A + y := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      field_simp [hy]; ring
    exact (hinv.congr_of_eventuallyEq hfn).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun y : ℝ => (t_a ^ 2 / 12) * ((A - y) ^ 2 / y) ^ 2)
      ((t_a ^ 2 / 6) * (A ^ 2 / x - 2 * A + x) * (1 - A ^ 2 / x ^ 2)) x := by
    have := (h2.pow 2).const_mul (t_a ^ 2 / 12)
    refine this.congr_deriv ?_
    have hval : (A - x) ^ 2 / x = A ^ 2 / x - 2 * A + x := by field_simp [hx]; ring
    rw [hval]; ring
  have hterm3 : HasDerivAt (fun y : ℝ => (lam / t_b ^ 2) * y ^ 2) (2 * (lam / t_b ^ 2) * x) x := by
    have := (hasDerivAt_pow 2 x).const_mul (lam / t_b ^ 2)
    refine this.congr_deriv ?_; simp; ring
  have hsum := (hterm1.add hterm2).add hterm3
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    unfold psi_k; dsimp only [Pi.add_apply, A])

lemma hasDerivAt_psi_k_deriv (t_a t_b lam : ℝ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (psi_k_deriv t_a t_b lam k) (psi_k_deriv2 t_a t_b lam k x) x := by
  set A := (k : ℝ) * Real.pi
  have hA : A ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_pos.ne'
  have hinv1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hinv2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hdiv2 : HasDerivAt (fun y : ℝ => A / y ^ 2) (-(2 * A / x ^ 3)) x := by
    have := (hasDerivAt_const x A).div hinv2 (pow_ne_zero 2 hx)
    refine this.congr_deriv ?_; field_simp [hx]; ring
  have h1a : HasDerivAt (fun y : ℝ => A / y - 1) (-(A / x ^ 2)) x := by
    have := (hinv1.const_mul A).sub_const 1
    refine this.congr_deriv ?_; field_simp [hx]
  have ht1 : HasDerivAt (fun y : ℝ => -(t_a ^ 2) * (A / y - 1) * (A / y ^ 2))
      (t_a ^ 2 * A * (3 * A - 2 * x) / x ^ 4) x := by
    have := (h1a.const_mul (-(t_a ^ 2))).mul hdiv2
    refine this.congr_deriv ?_; field_simp [hx]; ring
  have h2a : HasDerivAt (fun y : ℝ => A ^ 2 / y - 2 * A + y) (1 - A ^ 2 / x ^ 2) x := by
    have := ((hinv1.const_mul (A ^ 2)).sub_const (2 * A)).add (hasDerivAt_id x)
    refine this.congr_deriv ?_; field_simp [hx]; ring
  have h2b : HasDerivAt (fun y : ℝ => 1 - A ^ 2 / y ^ 2) (2 * A ^ 2 / x ^ 3) x := by
    have hq := (hasDerivAt_const x (A ^ 2)).div hinv2 (pow_ne_zero 2 hx)
    refine ((hasDerivAt_const x (1 : ℝ)).sub hq).congr_deriv ?_; field_simp [hx]; ring
  have ht2 : HasDerivAt (fun y : ℝ => (t_a ^ 2 / 6) * (A ^ 2 / y - 2 * A + y) * (1 - A ^ 2 / y ^ 2))
      ((t_a ^ 2 / 6) * ((1 - A ^ 2 / x ^ 2) ^ 2 + (A ^ 2 / x - 2 * A + x) * (2 * A ^ 2 / x ^ 3))) x := by
    have := (h2a.const_mul (t_a ^ 2 / 6)).mul h2b
    refine this.congr_deriv ?_; ring
  have ht3 : HasDerivAt (fun y : ℝ => 2 * (lam / t_b ^ 2) * y) (2 * lam / t_b ^ 2) x := by
    have := (hasDerivAt_id x).const_mul (2 * (lam / t_b ^ 2))
    refine this.congr_deriv ?_; ring
  have hsum : HasDerivAt (psi_k_deriv t_a t_b lam k)
      (t_a ^ 2 * A * (3 * A - 2 * x) / x ^ 4 +
        t_a ^ 2 / 6 * ((1 - A ^ 2 / x ^ 2) ^ 2 + (A ^ 2 / x - 2 * A + x) * (2 * A ^ 2 / x ^ 3)) +
        2 * lam / t_b ^ 2) x :=
    ((ht1.add ht2).add ht3).congr_of_eventuallyEq (Eventually.of_forall fun y => by
      unfold psi_k_deriv; dsimp only [Pi.add_apply, A])
  refine hsum.congr_deriv ?_
  unfold psi_k_deriv2
  dsimp only [A]
  field_simp [hx, hA]; ring

/-- **Global Strict Convexity of `ψ_k` on ALL of `(0, ∞)` (Theorem 4.3, eq. (2055)–(2065)):**
for `t_a > 0`, `t_b > 0`, `lam ≥ 0`, `k ≥ 1`, and ALL `x > 0`, `ψ_k''(x) > 0`. -/
theorem psi_k_deriv2_pos {t_a t_b lam x : ℝ} {k : ℕ}
    (hta : 0 < t_a) (htb : 0 < t_b) (hlam : 0 ≤ lam) (hk : 1 ≤ k) (hx : 0 < x) :
    0 < psi_k_deriv2 t_a t_b lam k x := by
  unfold psi_k_deriv2
  set A := (k : ℝ) * Real.pi
  set u := x / A
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hA3 : 3 < A := by have := Real.pi_gt_three; dsimp [A]; nlinarith
  have hA0 : 0 < A := by linarith
  have hu0 : 0 < u := div_pos hx hA0
  have hinner : 0 < 18 - 12 * u + A ^ 2 * (u - 1) ^ 2 * (u ^ 2 + 2 * u + 3) := by
    rcases le_or_gt u (3 / 2 : ℝ) with hu | hu
    · rcases eq_or_ne u 1 with hu1 | hne1
      · rw [hu1]; norm_num
      · have hsq : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
        have hpoly : 0 < u ^ 2 + 2 * u + 3 := by nlinarith
        have hprod : 0 < A ^ 2 * (u - 1) ^ 2 * (u ^ 2 + 2 * u + 3) := by positivity
        linarith
    · have hA2 : 9 < A ^ 2 := by nlinarith
      have hu1 : (1 / 4 : ℝ) < (u - 1) ^ 2 := by nlinarith
      have hpoly : 0 < u ^ 2 + 2 * u + 3 := by nlinarith
      have hprod : (9 / 4 : ℝ) * (u ^ 2 + 2 * u + 3) < A ^ 2 * (u - 1) ^ 2 * (u ^ 2 + 2 * u + 3) := by
        have h94 : (9 / 4 : ℝ) < A ^ 2 * (u - 1) ^ 2 := by nlinarith
        exact mul_lt_mul_of_pos_right h94 hpoly
      have hcomp : 18 - 12 * u + (9 / 4 : ℝ) * (u ^ 2 + 2 * u + 3) =
          (9 / 4 : ℝ) * (u - 5 / 3) ^ 2 + 37 / 2 := by ring
      nlinarith [sq_nonneg (u - 5 / 3 : ℝ)]
  have hpref : 0 < t_a ^ 2 * A ^ 2 / (6 * x ^ 4) := by positivity
  have hlam_nn : 0 ≤ 2 * lam / t_b ^ 2 := by positivity
  nlinarith

/-- Global strict convexity of `ψ_k` on `(0, ∞)`. -/
theorem strictConvexOn_psi_k {t_a t_b lam : ℝ} {k : ℕ}
    (hta : 0 < t_a) (htb : 0 < t_b) (hlam : 0 ≤ lam) (hk : 1 ≤ k) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (psi_k t_a t_b lam k) := by
  have hstrict_d : StrictMonoOn (psi_k_deriv t_a t_b lam k) (Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (hasDerivAt_psi_k_deriv t_a t_b lam hk hx.ne').continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        rw [(hasDerivAt_psi_k_deriv t_a t_b lam hk hx.ne').deriv]
        exact psi_k_deriv2_pos hta htb hlam hk hx)
  have hderiv_mono : StrictMonoOn (deriv (psi_k t_a t_b lam k)) (interior (Ioi (0 : ℝ))) := by
    intro x hx y hy hlt
    rw [interior_Ioi] at hx hy
    rw [(hasDerivAt_psi_k t_a t_b lam k hx.ne').deriv,
      (hasDerivAt_psi_k t_a t_b lam k hy.ne').deriv]
    exact hstrict_d hx hy hlt
  exact hderiv_mono.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun x hx => (hasDerivAt_psi_k t_a t_b lam k hx.ne').continuousAt.continuousWithinAt)

/-- Supporting tangent lower bound for `ψ_k` at any point `x₀ > 0` (used by `_min_psi_lobe_arb`). -/
theorem psi_k_tangent_le {t_a t_b lam x₀ x : ℝ} {k : ℕ}
    (hta : 0 < t_a) (htb : 0 < t_b) (hlam : 0 ≤ lam) (hk : 1 ≤ k)
    (hx₀ : 0 < x₀) (hx : 0 < x) :
    psi_k t_a t_b lam k x₀ + psi_k_deriv t_a t_b lam k x₀ * (x - x₀) ≤ psi_k t_a t_b lam k x := by
  rcases eq_or_ne x x₀ with rfl | hne
  · simp
  · have hmono : StrictMonoOn (psi_k_deriv t_a t_b lam k) (Ioi (0 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun y hy => (hasDerivAt_psi_k_deriv t_a t_b lam hk hy.ne').continuousAt.continuousWithinAt)
        (fun y hy => by
          rw [interior_Ioi] at hy
          rw [(hasDerivAt_psi_k_deriv t_a t_b lam hk hy.ne').deriv]
          exact psi_k_deriv2_pos hta htb hlam hk hy)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (psi_k t_a t_b lam k)
        (psi_k_deriv t_a t_b lam k) hlt
        (fun y hy => (hasDerivAt_psi_k t_a t_b lam k (hx.trans_le hy.1).ne').continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_psi_k t_a t_b lam k (hx.trans hy.1).ne')
      have hdc : psi_k_deriv t_a t_b lam k c < psi_k_deriv t_a t_b lam k x₀ :=
        hmono (hx.trans hc.1) hx₀ hc.2
      have hmul : (psi_k t_a t_b lam k x₀ - psi_k t_a t_b lam k x) =
          psi_k_deriv t_a t_b lam k c * (x₀ - x) := by
        have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hmv; linarith
      nlinarith
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (psi_k t_a t_b lam k)
        (psi_k_deriv t_a t_b lam k) hgt
        (fun y hy => (hasDerivAt_psi_k t_a t_b lam k (hx₀.trans_le hy.1).ne').continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_psi_k t_a t_b lam k (hx₀.trans hy.1).ne')
      have hdc : psi_k_deriv t_a t_b lam k x₀ < psi_k_deriv t_a t_b lam k c :=
        hmono hx₀ (hx₀.trans hc.1) hc.1
      have hmul : (psi_k t_a t_b lam k x - psi_k t_a t_b lam k x₀) =
          psi_k_deriv t_a t_b lam k c * (x - x₀) := by
        have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hmv; linarith
      nlinarith

/-- **Panel Supremum Bound (Theorem 4.3, Part (2), `_sup_lagrange_panel_arb`):**
on `t ∈ [t_a, t_b]` and `w ∈ (0, δ²]`, any `H` dominating `-t_a²/2` (`k = 0` lobe) and
`-ψ_k(x)` on all active left half-lobes `[(k - 1/2)π, min(kπ, δ t_b)]` (`1 ≤ k ≤ K`, where
`δ t_b ≤ (K + 1/2)π`) dominates `log|cos(√w t)| / w - λ w` uniformly on `[t_a, t_b] × (0, δ²]`. -/
theorem sup_lagrange_panel_le {t_a t_b δ lam H : ℝ} {K : ℕ}
    (hta : 0 < t_a) (htab : t_a ≤ t_b) (hδ : 0 < δ) (hlam : 0 ≤ lam)
    (hK : δ * t_b ≤ ((K : ℝ) + 1 / 2) * Real.pi)
    (h0 : -(t_a ^ 2) / 2 ≤ H)
    (hlobes : ∀ k ∈ Finset.Icc 1 K,
      ∀ x ∈ Icc (((k : ℝ) - 1 / 2) * Real.pi) (min ((k : ℝ) * Real.pi) (δ * t_b)),
        -psi_k t_a t_b lam k x ≤ H)
    {t w : ℝ} (ht : t ∈ Icc t_a t_b) (hw0 : 0 < w) (hwδ : w ≤ δ ^ 2)
    (hcos : Real.cos (Real.sqrt w * t) ≠ 0) :
    Real.log |Real.cos (Real.sqrt w * t)| / w - lam * w ≤ H := by
  have htpos : 0 < t := hta.trans_le ht.1
  have htb : 0 < t_b := hta.trans_le htab
  set x : ℝ := Real.sqrt w * t
  have hxpos : 0 < x := mul_pos (Real.sqrt_pos.mpr hw0) htpos
  have hsw_le : Real.sqrt w ≤ δ := by
    rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt hwδ
  have hx_le : x ≤ δ * t_b := mul_le_mul hsw_le ht.2 htpos.le hδ.le
  have hw_eq : w = x ^ 2 / t ^ 2 := by
    dsimp [x]; rw [mul_pow, Real.sq_sqrt hw0.le]; field_simp [htpos.ne']
  -- Case 1: `k = 0` lobe `x ∈ (0, π/2]`:
  rcases le_or_gt x (Real.pi / 2) with hx0 | hx0
  · have hcos_pos : 0 < Real.cos x := by
      have hge := (cos_le_exp_neg_sq_div_two (by rw [abs_of_pos hxpos]; exact hx0)).1
      exact lt_of_le_of_ne hge (Ne.symm hcos)
    have hlog_le : Real.log |Real.cos x| ≤ -(x ^ 2) / 2 := by
      rw [abs_of_pos hcos_pos]
      have hle := (cos_le_exp_neg_sq_div_two (by rw [abs_of_pos hxpos]; exact hx0)).2
      calc Real.log (Real.cos x) ≤ Real.log (Real.exp (-(x ^ 2) / 2)) :=
            Real.log_le_log hcos_pos hle
        _ = -(x ^ 2) / 2 := Real.log_exp _
    have hdiv : Real.log |Real.cos x| / w ≤ -(t ^ 2) / 2 := by
      rw [div_le_iff₀ hw0]
      calc Real.log |Real.cos x| ≤ -(x ^ 2) / 2 := hlog_le
        _ = -(t ^ 2) / 2 * w := by rw [hw_eq]; field_simp [htpos.ne']
    have ht_sq : t_a ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
    have hlamw : 0 ≤ lam * w := mul_nonneg hlam hw0.le
    linarith
  -- Case 2: `x > π/2`; locate nearest integer multiple `k π` (`k ≥ 1`):
  · set kZ : ℤ := Int.floor ((x + Real.pi / 2) / Real.pi)
    have hk_ge1 : (1 : ℤ) ≤ kZ := by
      refine Int.le_floor.mpr ?_
      rw [Int.cast_one, le_div_iff₀ Real.pi_pos]; linarith
    set k : ℕ := kZ.toNat
    have hk_cast : (k : ℝ) = (kZ : ℝ) := by
      have : (k : ℤ) = kZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hk1 : 1 ≤ k := by omega
    have hk_le_floor : (k : ℝ) ≤ (x + Real.pi / 2) / Real.pi := by
      rw [hk_cast]; exact Int.floor_le _
    have hk_gt_floor : (x + Real.pi / 2) / Real.pi < (k : ℝ) + 1 := by
      rw [hk_cast]; exact Int.lt_floor_add_one _
    have habs_k : ∀ y : ℝ, ∀ n : ℕ, |Real.cos (y + (n : ℝ) * Real.pi)| = |Real.cos y| := by
      intro y n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, show y + ((n : ℝ) + 1) * Real.pi = (y + (n : ℝ) * Real.pi) + Real.pi by ring,
          Real.cos_add_pi, abs_neg, ih]
    have hx_ge_le : ((k : ℝ) - 1 / 2) * Real.pi ≤ x := by
      have := (le_div_iff₀ Real.pi_pos).mp hk_le_floor; linarith
    have hx_ge : ((k : ℝ) - 1 / 2) * Real.pi < x := by
      refine lt_of_le_of_ne hx_ge_le fun heq => ?_
      have hxeq : x = -(Real.pi / 2) + (k : ℝ) * Real.pi := by linarith
      have h0 : |Real.cos x| = 0 := by
        rw [hxeq, habs_k, Real.cos_neg, Real.cos_pi_div_two, abs_zero]
      exact hcos (abs_eq_zero.mp h0)
    have hx_lt : x < ((k : ℝ) + 1 / 2) * Real.pi := by
      have := (div_lt_iff₀ Real.pi_pos).mp hk_gt_floor; linarith
    have hk_le_K : k ≤ K := by
      by_contra hgt
      push Not at hgt
      have hge : ((K : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [Real.pi_pos]
    have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hk_le_K⟩
    rcases le_or_gt x ((k : ℝ) * Real.pi) with hleft | hright
    · -- Left half-lobe `x ∈ ((k - 1/2)π, kπ]`:
      set z : ℝ := (k : ℝ) * Real.pi - x
      have hz0 : 0 ≤ z := sub_nonneg.mpr hleft
      have hz1 : z < Real.pi / 2 := by dsimp [z]; linarith
      have hcos_eq : |Real.cos x| = Real.cos z := by
        have hxz : x = -z + (k : ℝ) * Real.pi := by dsimp [z]; ring
        rw [hxz, habs_k, Real.cos_neg]
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hz1.le⟩)
      have hlog_z : Real.log |Real.cos x| ≤ -(z ^ 2) / 2 - z ^ 4 / 12 := by
        rw [hcos_eq]; exact log_cos_le_neg_sq_div_two_sub_pow_four hz0 hz1
      have hdiv : Real.log |Real.cos x| / w ≤ -(t_a ^ 2 / 2) * ((k : ℝ) * Real.pi / x - 1) ^ 2 -
          (t_a ^ 2 / 12) * (((k : ℝ) * Real.pi - x) ^ 2 / x) ^ 2 := by
        have hstep1 : Real.log |Real.cos x| / w ≤ (-(z ^ 2) / 2 - z ^ 4 / 12) / w :=
          div_le_div_of_nonneg_right hlog_z hw0.le
        have hstep2 : (-(z ^ 2) / 2 - z ^ 4 / 12) / w =
            -(t ^ 2 / 2) * ((k : ℝ) * Real.pi / x - 1) ^ 2 -
              (t ^ 2 / 12) * (((k : ℝ) * Real.pi - x) ^ 2 / x) ^ 2 := by
          rw [hw_eq]; dsimp only [z]; field_simp [hxpos.ne', htpos.ne']
        rw [hstep2] at hstep1
        have htsq : t_a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hta.le ht.1 2
        have hq1 : 0 ≤ ((k : ℝ) * Real.pi / x - 1) ^ 2 := sq_nonneg _
        have hq2 : 0 ≤ (((k : ℝ) * Real.pi - x) ^ 2 / x) ^ 2 := sq_nonneg _
        have hc1 : (t_a ^ 2 / 2) * ((k : ℝ) * Real.pi / x - 1) ^ 2 ≤
            (t ^ 2 / 2) * ((k : ℝ) * Real.pi / x - 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hq1
        have hc2 : (t_a ^ 2 / 12) * (((k : ℝ) * Real.pi - x) ^ 2 / x) ^ 2 ≤
            (t ^ 2 / 12) * (((k : ℝ) * Real.pi - x) ^ 2 / x) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hq2
        linarith
      have hlam_ge : (lam / t_b ^ 2) * x ^ 2 ≤ lam * w := by
        rw [hw_eq]
        have htsq : t ^ 2 ≤ t_b ^ 2 := pow_le_pow_left₀ htpos.le ht.2 2
        have hdiv_le : x ^ 2 / t_b ^ 2 ≤ x ^ 2 / t ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos htpos) htsq
        calc (lam / t_b ^ 2) * x ^ 2 = lam * (x ^ 2 / t_b ^ 2) := by ring
          _ ≤ lam * (x ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left hdiv_le hlam
      have hpsi_le : Real.log |Real.cos x| / w - lam * w ≤ -psi_k t_a t_b lam k x := by
        unfold psi_k; linarith
      exact hpsi_le.trans (hlobes k hk_mem x ⟨hx_ge.le, le_min hleft hx_le⟩)
    · -- Right half-lobe `x ∈ (kπ, (k + 1/2)π)`: dominated by `-ψ_k(kπ)`!
      have hlog_np : Real.log |Real.cos x| ≤ 0 :=
        Real.log_nonpos (abs_nonneg _) (Real.abs_cos_le_one _)
      have hdiv_np : Real.log |Real.cos x| / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_np hw0.le
      have hlam_ge : (lam / t_b ^ 2) * ((k : ℝ) * Real.pi) ^ 2 ≤ lam * w := by
        rw [hw_eq]
        have hx2_ge : ((k : ℝ) * Real.pi) ^ 2 ≤ x ^ 2 := by nlinarith [Real.pi_pos]
        have htsq : t ^ 2 ≤ t_b ^ 2 := by nlinarith [ht.2]
        have h1 : ((k : ℝ) * Real.pi) ^ 2 / t_b ^ 2 ≤ x ^ 2 / t ^ 2 :=
          (div_le_div_of_nonneg_right hx2_ge (sq_nonneg t_b)).trans
            (div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos htpos) htsq)
        calc (lam / t_b ^ 2) * ((k : ℝ) * Real.pi) ^ 2 = lam * (((k : ℝ) * Real.pi) ^ 2 / t_b ^ 2) := by ring
          _ ≤ lam * (x ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left h1 hlam
      have hpsi_kpi : psi_k t_a t_b lam k ((k : ℝ) * Real.pi) =
          (lam / t_b ^ 2) * ((k : ℝ) * Real.pi) ^ 2 := by
        unfold psi_k
        have hkpi_ne : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_pos.ne'
        rw [div_self hkpi_ne, sub_self]; ring
      have hmem_kpi : (k : ℝ) * Real.pi ∈ Icc (((k : ℝ) - 1 / 2) * Real.pi) (min ((k : ℝ) * Real.pi) (δ * t_b)) :=
        ⟨by linarith [Real.pi_pos], le_min le_rfl (hright.le.trans hx_le)⟩
      have hH_kpi := hlobes k hk_mem ((k : ℝ) * Real.pi) hmem_kpi
      rw [hpsi_kpi] at hH_kpi
      linarith

/-! ## 3. Part (3): 2-Point Gaussian-Averaged Neyman–Pearson `Φ_{μ,Δ,τ}` and `F_cap(S)` -/

/-- 2-point Gaussian-averaged Neyman–Pearson potential
`Φ_{μ,Δ,τ}(w) = E_{M ~ (1/2) N(μ-Δ, τ²) + (1/2) N(μ+Δ, τ²)}[(w - M)_+ + (-w - M)_+]`. -/
noncomputable def Phi2pt (μ Δ τ w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * symPosPartGauss (μ - Δ) τ w + (1 / 2 : ℝ) * symPosPartGauss (μ + Δ) τ w

lemma gaussExpect_id : gaussExpect (fun z => z) = 0 := by
  unfold gaussExpect
  have hcomp := Measure.integral_comp_mul_left (fun z : ℝ => z * stdNormalPdf z) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
  have hneg : ∫ z : ℝ, ((-1 : ℝ) * z) * stdNormalPdf ((-1 : ℝ) * z) =
      -(∫ z : ℝ, z * stdNormalPdf z) := by
    rw [← integral_neg]
    congr 1; funext z
    rw [show (-1 : ℝ) * z = -z by ring, stdNormalPdf_neg]; ring
  linarith

/-- Pointwise unconditional Neyman–Pearson inequality for `h ∈ {-1, 0, +1}` and any `M, w : ℝ`
(including `M < 0`!). -/
lemma pointwise_NP_ternary {h : ℝ} (hh : h = -1 ∨ h = 0 ∨ h = 1) (w M : ℝ) :
    h * w ≤ M * |h| + posPart (w - M) + posPart (-w - M) := by
  unfold posPart
  rcases hh with rfl | rfl | rfl
  · simp only [neg_one_mul, abs_neg, abs_one, mul_one]
    linarith [le_max_left (-w - M) 0, le_max_right (w - M) 0]
  · simp only [zero_mul, abs_zero, mul_zero, zero_add]
    linarith [le_max_right (w - M) 0, le_max_right (-w - M) 0]
  · simp only [one_mul, abs_one, mul_one]
    linarith [le_max_left (w - M) 0, le_max_right (-w - M) 0]

/-- Expectation Neyman–Pearson bound with `Φ_{μ,Δ,τ}`:
for any `{-1, 0, +1}`-valued `h`, `E[h W] ≤ E[|h|] μ + E[Φ_{μ,Δ,τ}(W)]`. -/
theorem E_mul_le_Phi2pt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h W : (ι → Bool) → ℝ) (hh : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1) (μ Δ τ : ℝ) :
    E (fun x => h x * W x) ≤ E (fun x => |h x|) * μ + E (fun x => Phi2pt μ Δ τ (W x)) := by
  have hint_id : Integrable (fun z : ℝ => z * stdNormalPdf z) :=
    (integrable_pow_mul_stdNormalPdf 1).congr (Eventually.of_forall fun z => by dsimp only; ring)
  have hpt : ∀ x : ι → Bool, h x * W x ≤ |h x| * μ + Phi2pt μ Δ τ (W x) := by
    intro x
    have h1 : ∀ m : ℝ, h x * W x ≤ m * |h x| + symPosPartGauss m τ (W x) := by
      intro m
      have hint_L : Integrable (fun z : ℝ => (h x * W x) * stdNormalPdf z) :=
        integrable_stdNormalPdf.const_mul _
      have hint_M : Integrable (fun z : ℝ => ((m + τ * z) * |h x|) * stdNormalPdf z) := by
        have ha := integrable_stdNormalPdf.const_mul (m * |h x|)
        have hb := hint_id.const_mul (τ * |h x|)
        exact (ha.add hb).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
      have hint_S : Integrable (fun z : ℝ =>
          (posPart (W x - (m + τ * z)) + posPart (-W x - (m + τ * z))) * stdNormalPdf z) := by
        have hrew : (fun z : ℝ => (posPart (W x - (m + τ * z)) + posPart (-W x - (m + τ * z))) * stdNormalPdf z) =
            fun z => posPart ((W x - m) + (-τ) * z) * stdNormalPdf z +
              posPart ((-W x - m) + (-τ) * z) * stdNormalPdf z := funext fun z => by ring_nf
        rw [hrew]
        exact (integrable_posPart_affine_mul_stdNormalPdf _ _).add
          (integrable_posPart_affine_mul_stdNormalPdf _ _)
      have hmono : gaussExpect (fun _ => h x * W x) ≤
          gaussExpect (fun z => (m + τ * z) * |h x| +
            (posPart (W x - (m + τ * z)) + posPart (-W x - (m + τ * z)))) := by
        unfold gaussExpect
        refine integral_mono hint_L (by
          have hrew : (fun z : ℝ => ((m + τ * z) * |h x| +
                (posPart (W x - (m + τ * z)) + posPart (-W x - (m + τ * z)))) * stdNormalPdf z) =
              fun z => ((m + τ * z) * |h x|) * stdNormalPdf z +
                (posPart (W x - (m + τ * z)) + posPart (-W x - (m + τ * z))) * stdNormalPdf z :=
            funext fun z => by ring
          rw [hrew]; exact hint_M.add hint_S) fun z => ?_
        refine mul_le_mul_of_nonneg_right ?_ (stdNormalPdf_nonneg z)
        linarith [pointwise_NP_ternary (hh x) (W x) (m + τ * z)]
      rw [gaussExpect_const] at hmono
      have hsplit : gaussExpect (fun z => (m + τ * z) * |h x| +
            (posPart (W x - (m + τ * z)) + posPart (-W x - (m + τ * z)))) =
          m * |h x| + symPosPartGauss m τ (W x) := by
        unfold gaussExpect symPosPartGauss
        have hrew : (fun z : ℝ => ((m + τ * z) * |h x| +
              (posPart (W x - (m + τ * z)) + posPart (-W x - (m + τ * z)))) * stdNormalPdf z) =
            fun z => ((m + τ * z) * |h x|) * stdNormalPdf z +
              (posPart (W x - (m + τ * z)) + posPart (-W x - (m + τ * z))) * stdNormalPdf z :=
          funext fun z => by ring
        rw [hrew, integral_add hint_M hint_S]
        congr 1
        have hM2 : (fun z : ℝ => ((m + τ * z) * |h x|) * stdNormalPdf z) =
            fun z => (m * |h x|) * stdNormalPdf z + (τ * |h x|) * (z * stdNormalPdf z) :=
          funext fun z => by ring
        rw [hM2, integral_add (integrable_stdNormalPdf.const_mul _) (hint_id.const_mul _),
          integral_const_mul, integral_const_mul, integral_stdNormalPdf]
        have hz0 : ∫ z : ℝ, z * stdNormalPdf z = 0 := gaussExpect_id
        rw [hz0]; ring
      linarith
    have hA := h1 (μ - Δ)
    have hB := h1 (μ + Δ)
    unfold Phi2pt; linarith
  have hE := E_mono hpt
  have hrhs : E (fun x => |h x| * μ + Phi2pt μ Δ τ (W x)) =
      E (fun x => |h x|) * μ + E (fun x => Phi2pt μ Δ τ (W x)) := by
    have hrew : (fun x => |h x| * μ + Phi2pt μ Δ τ (W x)) =
        fun x => μ * |h x| + Phi2pt μ Δ τ (W x) := funext fun x => by ring
    rw [hrew, E_add, E_smul]; ring
  linarith

/-- Closed-form Gaussian expectation `E[Φ_{μ,Δ,τ}(Z)]` (`_G_2pt_arb`, line 3605). -/
theorem gaussExpect_Phi2pt (μ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let σ := Real.sqrt (1 + τ ^ 2)
    gaussExpect (Phi2pt μ Δ τ) =
      (σ * stdNormalPdf ((μ - Δ) / σ) - (μ - Δ) * PhiNegReal ((μ - Δ) / σ)) +
      (σ * stdNormalPdf ((μ + Δ) / σ) - (μ + Δ) * PhiNegReal ((μ + Δ) / σ)) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hint_sym : ∀ m : ℝ, Integrable (fun z : ℝ => symPosPartGauss m τ z * stdNormalPdf z) := by
    intro m
    have hdom : Integrable (fun z : ℝ => (2 * (|z| + |m| + τ * a0)) * stdNormalPdf z) := by
      have h0 := integrable_stdNormalPdf.const_mul (2 * (|m| + τ * a0) + 2)
      have h2 := (integrable_pow_mul_stdNormalPdf 2).const_mul 2
      have hdom2 : Integrable (fun z : ℝ => (2 * (|m| + τ * a0) + 2) * stdNormalPdf z +
          2 * (z ^ 2 * stdNormalPdf z)) := h0.add h2
      refine hdom2.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
      have hnn : 0 ≤ 2 * (|z| + |m| + τ * a0) := by positivity [a0_pos.le]
      rw [abs_of_nonneg hnn]
      have hz : |z| ≤ 1 + z ^ 2 := by
        rcases le_or_gt |z| 1 with h | h
        · linarith [sq_nonneg z]
        · rw [← sq_abs]; nlinarith [abs_nonneg z]
      have hbound : 2 * (|z| + |m| + τ * a0) ≤ (2 * (|m| + τ * a0) + 2) + 2 * z ^ 2 := by linarith
      calc 2 * (|z| + |m| + τ * a0) * stdNormalPdf z
          ≤ ((2 * (|m| + τ * a0) + 2) + 2 * z ^ 2) * stdNormalPdf z :=
            mul_le_mul_of_nonneg_right hbound (stdNormalPdf_nonneg z)
        _ = (2 * (|m| + τ * a0) + 2) * stdNormalPdf z + 2 * (z ^ 2 * stdNormalPdf z) := by ring
    refine hdom.mono' (by
      have hc : Continuous (symPosPartGauss m τ) :=
        continuous_iff_continuousAt.mpr fun w => (hasDerivAt_symPosPartGauss m hτ w).continuousAt
      exact Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ symPosPartGauss m τ z := by
      unfold symPosPartGauss gaussExpect posPart
      exact integral_nonneg fun u => mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
        (stdNormalPdf_nonneg u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_pos (stdNormalPdf_pos z)]
    refine mul_le_mul_of_nonneg_right ?_ (stdNormalPdf_nonneg z)
    -- `symPosPartGauss m τ z ≤ 2 (|z| + |m| + τ a₀)`:
    unfold symPosPartGauss gaussExpect posPart
    have hpt : ∀ u : ℝ, (max (z - (m + τ * u)) 0 + max (-z - (m + τ * u)) 0) * stdNormalPdf u ≤
        (2 * (|z| + |m| + τ * |u|)) * stdNormalPdf u := fun u => by
      refine mul_le_mul_of_nonneg_right ?_ (stdNormalPdf_nonneg u)
      have hA : max (z - (m + τ * u)) 0 ≤ |z| + |m| + τ * |u| := max_le (by
        have h1 := le_abs_self z; have h2 := neg_le_abs m; have h3 := neg_le_abs u
        nlinarith [hτ]) (by positivity)
      have hB : max (-z - (m + τ * u)) 0 ≤ |z| + |m| + τ * |u| := max_le (by
        have h1 := neg_le_abs z; have h2 := neg_le_abs m; have h3 := neg_le_abs u
        nlinarith [hτ]) (by positivity)
      linarith
    have hint1 : Integrable (fun u : ℝ =>
        (max (z - (m + τ * u)) 0 + max (-z - (m + τ * u)) 0) * stdNormalPdf u) := by
      have hrew : (fun u : ℝ => (max (z - (m + τ * u)) 0 + max (-z - (m + τ * u)) 0) * stdNormalPdf u) =
          fun u => posPart ((z - m) + (-τ) * u) * stdNormalPdf u +
            posPart ((-z - m) + (-τ) * u) * stdNormalPdf u := funext fun u => by unfold posPart; ring_nf
      rw [hrew]
      exact (integrable_posPart_affine_mul_stdNormalPdf _ _).add
        (integrable_posPart_affine_mul_stdNormalPdf _ _)
    have hint2 : Integrable (fun u : ℝ => (2 * (|z| + |m| + τ * |u|)) * stdNormalPdf u) := by
      have h0 := integrable_stdNormalPdf.const_mul (2 * (|z| + |m|))
      have habs : Integrable (fun u : ℝ => |u| * stdNormalPdf u) := by
        have hd := (integrable_stdNormalPdf.add (integrable_pow_mul_stdNormalPdf 2))
        refine hd.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (stdNormalPdf_pos u)]
        have hu : |u| ≤ 1 + u ^ 2 := by
          rcases le_or_gt |u| 1 with h | h
          · linarith [sq_nonneg u]
          · rw [← sq_abs]; nlinarith [abs_nonneg u]
        dsimp only [Pi.add_apply]; nlinarith [stdNormalPdf_nonneg u]
      exact (h0.add (habs.const_mul (2 * τ))).congr (Eventually.of_forall fun u => by dsimp only [Pi.add_apply]; ring)
    have hle := integral_mono hint1 hint2 hpt
    have heval : ∫ u : ℝ, (2 * (|z| + |m| + τ * |u|)) * stdNormalPdf u = 2 * (|z| + |m| + τ * a0) := by
      have hrew : (fun u : ℝ => (2 * (|z| + |m| + τ * |u|)) * stdNormalPdf u) =
          fun u => (2 * (|z| + |m|)) * stdNormalPdf u + (2 * τ) * (|u| * stdNormalPdf u) :=
        funext fun u => by ring
      have habs : Integrable (fun u : ℝ => |u| * stdNormalPdf u) := by
        have hd := (integrable_stdNormalPdf.add (integrable_pow_mul_stdNormalPdf 2))
        refine hd.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (stdNormalPdf_pos u)]
        have hu : |u| ≤ 1 + u ^ 2 := by
          rcases le_or_gt |u| 1 with h | h
          · linarith [sq_nonneg u]
          · rw [← sq_abs]; nlinarith [abs_nonneg u]
        dsimp only [Pi.add_apply]; nlinarith [stdNormalPdf_nonneg u]
      rw [hrew, integral_add (integrable_stdNormalPdf.const_mul _) (habs.const_mul _),
        integral_const_mul, integral_const_mul, integral_stdNormalPdf]
      have ha0 : ∫ u : ℝ, |u| * stdNormalPdf u = a0 := gaussExpect_abs
      rw [ha0]; ring
    linarith
  unfold gaussExpect Phi2pt
  have hrew : (fun z : ℝ => ((1 / 2 : ℝ) * symPosPartGauss (μ - Δ) τ z +
      (1 / 2 : ℝ) * symPosPartGauss (μ + Δ) τ z) * stdNormalPdf z) =
      fun z => (1 / 2 : ℝ) * (symPosPartGauss (μ - Δ) τ z * stdNormalPdf z) +
        (1 / 2 : ℝ) * (symPosPartGauss (μ + Δ) τ z * stdNormalPdf z) := funext fun z => by ring
  rw [hrew, integral_add ((hint_sym (μ - Δ)).const_mul _) ((hint_sym (μ + Δ)).const_mul _),
    integral_const_mul, integral_const_mul]
  change (1 / 2 : ℝ) * gaussExpect (symPosPartGauss (μ - Δ) τ) +
    (1 / 2 : ℝ) * gaussExpect (symPosPartGauss (μ + Δ) τ) = _
  rw [gaussExpect_symPosPartGauss (μ - Δ) hτ, gaussExpect_symPosPartGauss (μ + Δ) hτ,
    symPosPartGauss_at_zero (μ - Δ) hσ, symPosPartGauss_at_zero (μ + Δ) hσ]
  ring

/-- **Exact Fourier Representation for `Φ_{μ,Δ,τ}` (Theorem 4.3, eq. (2079)):**
`E[Φ_{μ,Δ,τ}(W)] - E[Φ_{μ,Δ,τ}(Z)] = (2/π) ∫_{t>0} (cos(μ t) cos(Δ t) e^{-τ² t² / 2} / t²) (e^{-t²/2} - ∏ cos(uⱼ t)) dt`. -/
theorem E_Phi2pt_sub_gauss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (μ Δ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    E (fun x => Phi2pt μ Δ τ (radSum u x)) - gaussExpect (Phi2pt μ Δ τ) =
      (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        (Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)) := by
  have hA := E_symPosPartGauss_sub_gauss u (μ - Δ) hτ
  have hB := E_symPosPartGauss_sub_gauss u (μ + Δ) hτ
  have hG := gaussExpect_Phi2pt μ Δ hτ
  have hσ : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hG2 : gaussExpect (Phi2pt μ Δ τ) =
      (1 / 2 : ℝ) * symPosPartGauss (μ - Δ) (Real.sqrt (1 + τ ^ 2)) 0 +
      (1 / 2 : ℝ) * symPosPartGauss (μ + Δ) (Real.sqrt (1 + τ ^ 2)) 0 := by
    rw [hG, symPosPartGauss_at_zero (μ - Δ) hσ, symPosPartGauss_at_zero (μ + Δ) hσ]; ring
  have hE2 : E (fun x => Phi2pt μ Δ τ (radSum u x)) =
      (1 / 2 : ℝ) * E (fun x => symPosPartGauss (μ - Δ) τ (radSum u x)) +
      (1 / 2 : ℝ) * E (fun x => symPosPartGauss (μ + Δ) τ (radSum u x)) := by
    unfold Phi2pt; rw [E_add, E_smul, E_smul]
  have hint_m : ∀ m : ℝ, IntegrableOn (fun t : ℝ =>
      (Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
        (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) (Ioi (0 : ℝ)) volume := by
    intro m
    have hsum : IntegrableOn (fun t : ℝ =>
        (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (m * t) *
          Real.exp (-(τ ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι) (Ioi (0 : ℝ)) volume :=
      (integrable_finsetSum Finset.univ fun x _ =>
        integrableOn_one_sub_cos_div_sq_mul_exp m hτ (radSum u x)).div_const _
    have hprod : IntegrableOn (fun t : ℝ =>
        ((1 - ∏ j, Real.cos (u j * t)) / t ^ 2) * Real.cos (m * t) *
          Real.exp (-(τ ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
      refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      have hpull : (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) *
          Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι =
          E (fun x => 1 - Real.cos (t * radSum u x)) / t ^ 2 *
            Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
        unfold E; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]; ring
      rw [hpull]
      have hrew : (fun x : ι → Bool => 1 - Real.cos (t * radSum u x)) =
          fun x => (1 : ℝ) + (-1 : ℝ) * Real.cos (t * radSum u x) := funext fun x => by ring
      rw [hrew, E_add, E_const, E_smul, E_cos_radSum]
      have hcomm : ∏ j, Real.cos (t * u j) = ∏ j, Real.cos (u j * t) :=
        Finset.prod_congr rfl fun j _ => by rw [mul_comm]
      rw [hcomm]; ring
    have hexp : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) *
          Real.exp (-(τ ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
      have hb : 0 < τ ^ 2 / 2 := by positivity
      have hd : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
          (Ioi (0 : ℝ)) volume :=
        (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by ring_nf)).const_mul
          (1 / 2)).integrableOn
      refine hd.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
        have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
      have h1 : |1 - Real.exp (-(t ^ 2) / 2)| / t ^ 2 ≤ 1 / 2 := by
        rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos ht)]; linarith
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1)
        (Real.exp_pos _).le
    exact (hprod.sub hexp).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  rw [hE2, hG2]
  have hlin : (1 / 2 : ℝ) * E (fun x => symPosPartGauss (μ - Δ) τ (radSum u x)) +
      (1 / 2 : ℝ) * E (fun x => symPosPartGauss (μ + Δ) τ (radSum u x)) -
      ((1 / 2 : ℝ) * symPosPartGauss (μ - Δ) (Real.sqrt (1 + τ ^ 2)) 0 +
       (1 / 2 : ℝ) * symPosPartGauss (μ + Δ) (Real.sqrt (1 + τ ^ 2)) 0) =
      (1 / 2 : ℝ) * (E (fun x => symPosPartGauss (μ - Δ) τ (radSum u x)) -
        symPosPartGauss (μ - Δ) (Real.sqrt (1 + τ ^ 2)) 0) +
      (1 / 2 : ℝ) * (E (fun x => symPosPartGauss (μ + Δ) τ (radSum u x)) -
        symPosPartGauss (μ + Δ) (Real.sqrt (1 + τ ^ 2)) 0) := by ring
  rw [hlin, hA, hB]
  have hcomb : (1 / 2 : ℝ) * ((2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        (Real.cos ((μ - Δ) * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) +
      (1 / 2 : ℝ) * ((2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        (Real.cos ((μ + Δ) * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) =
      (2 / Real.pi) * ((1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ),
        (Real.cos ((μ - Δ) * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) +
        (1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ),
        (Real.cos ((μ + Δ) * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)))) := by ring
  rw [hcomb, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint_m (μ - Δ)).const_mul _) ((hint_m (μ + Δ)).const_mul _)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have htrig : (1 / 2 : ℝ) * Real.cos ((μ - Δ) * t) + (1 / 2 : ℝ) * Real.cos ((μ + Δ) * t) =
      Real.cos (μ * t) * Real.cos (Δ * t) := by
    rw [show (μ - Δ) * t = μ * t - Δ * t by ring, show (μ + Δ) * t = μ * t + Δ * t by ring,
      Real.cos_sub, Real.cos_add]; ring
  calc (1 / 2 : ℝ) * ((Real.cos ((μ - Δ) * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) +
        (1 / 2 : ℝ) * ((Real.cos ((μ + Δ) * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)))
      = ((1 / 2 : ℝ) * Real.cos ((μ - Δ) * t) + (1 / 2 : ℝ) * Real.cos ((μ + Δ) * t)) *
          (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2 * (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) := by ring
    _ = _ := by rw [htrig]; ring

/-- Panel-integral decomposition helper for a monotone finite cut grid `c : Fin (N + 1) → ℝ`. -/
lemma setIntegral_Ioc_fin_sum {N : ℕ} {f : ℝ → ℝ} {c : Fin (N + 1) → ℝ}
    (hc : ∀ i : Fin N, c i.castSucc ≤ c i.succ)
    (hint : IntegrableOn f (Ioc (c 0) (c (Fin.last N))) volume) :
    ∫ t in Ioc (c 0) (c (Fin.last N)), f t =
      ∑ i : Fin N, ∫ t in Ioc (c i.castSucc) (c i.succ), f t := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h0n : c 0 ≤ c (Fin.last n).castSucc := by
      have hmono_fin : ∀ m : Fin (n + 2), c 0 ≤ c m := fun m => by
        induction m using Fin.induction with
        | zero => exact le_rfl
        | succ j ihj => exact ihj.trans (hc j)
      exact hmono_fin (Fin.last n).castSucc
    have hlast : c (Fin.last n).castSucc ≤ c (Fin.last (n + 1)) := hc (Fin.last n)
    have hunion : Ioc (c 0) (c (Fin.last (n + 1))) =
        Ioc (c 0) (c (Fin.last n).castSucc) ∪ Ioc (c (Fin.last n).castSucc) (c (Fin.last (n + 1))) :=
      (Ioc_union_Ioc_eq_Ioc h0n hlast).symm
    have hdisj : Disjoint (Ioc (c 0) (c (Fin.last n).castSucc))
        (Ioc (c (Fin.last n).castSucc) (c (Fin.last (n + 1)))) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right hlast))
      (hint.mono_set (Ioc_subset_Ioc_left h0n)),
      Fin.sum_univ_castSucc]
    congr 1
    exact ih (c := fun j : Fin (n + 1) => c j.castSucc) (fun i => hc i.castSucc)
      (hint.mono_set (Ioc_subset_Ioc_right hlast))

/-- Exact `F_cap(S)` upper bound functional (Theorem 4.3, eq. (2020)). -/
noncomputable def F_cap {J : ℕ} (M_body I_exp_tot : ℝ)
    (c lam H : Fin J → ℝ) (S : ℝ) : ℝ :=
  M_body * S + I_exp_tot + ∑ j : Fin J, c j * min 1 (Real.exp (lam j * S + H j))

/-- **Theorem 4.3, Part (3) — Complete Zero-Float `F_cap(S)` Bound (eq. (2017)):**
given explicit body panel cuts `s_cuts` (`0 = s_0 ≤ ... ≤ s_K = T_b ≤ T_cut`), tail panel cuts
`t_cuts` (`0 < t_0 ≤ T_cut`, `t_0 ≤ t_1 ≤ ... ≤ t_J = t_max`), panel upper bounds
`κ_b ≥ max(0, sup cos(μ t) cos(Δ t))` on `[s_k, s_{k+1}]`, `κ_abs ≥ sup |cos(μ t) cos(Δ t)|`,
`κ_pos ≥ max(0, sup cos(μ t) cos(Δ t))`, and Lagrange panel bounds `H_j ≥ sup H_{λ_j}` on `[t_j, t_{j+1}]`:
`E[Φ_{μ,Δ,τ}(W)] - E[Φ_{μ,Δ,τ}(Z)] ≤ F_cap M_body I_exp_tot c lam H S`. -/
theorem s4_lagrange_Fcap_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {K J : ℕ}
    (u : ι → ℝ) {δ μ Δ τ α_body : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ)
    (hnorm : ∑ j : ι, u j ^ 2 = 1) (hcap : ∀ j, |u j| ≤ δ)
    (hα_pos : 0 < α_body) (hα_le : α_body ≤ 1 - (3 / 5 : ℝ) * δ ^ 2 + τ ^ 2)
    -- Body panel witness `s_cuts`:
    (s_cuts : Fin (K + 1) → ℝ) (κ_b : Fin K → ℝ)
    (hs0 : s_cuts 0 = 0)
    (hs_mono : ∀ k : Fin K, s_cuts k.castSucc ≤ s_cuts k.succ)
    (hs_end : s_cuts (Fin.last K) ≤ Real.pi / (2 * δ))
    (hκb_nn : ∀ k : Fin K, 0 ≤ κ_b k)
    (hκb : ∀ k : Fin K, ∀ t ∈ Ioc (s_cuts k.castSucc) (s_cuts k.succ),
      Real.cos (μ * t) * Real.cos (Δ * t) ≤ κ_b k)
    -- Tail panel witness `(t_cuts, lam, κ_abs, κ_pos, H)`:
    (t_cuts : Fin (J + 1) → ℝ) (lam κ_abs κ_pos H : Fin J → ℝ)
    (ht0_pos : 0 < t_cuts 0) (ht0_le : t_cuts 0 ≤ Real.pi / (2 * δ))
    (ht_mono : ∀ j : Fin J, t_cuts j.castSucc ≤ t_cuts j.succ)
    (ht_end : Real.pi / (2 * δ) ≤ t_cuts (Fin.last J))
    (hκabs_nn : ∀ j : Fin J, 0 ≤ κ_abs j)
    (hκabs : ∀ j : Fin J, ∀ t ∈ Ioc (t_cuts j.castSucc) (t_cuts j.succ),
      |Real.cos (μ * t) * Real.cos (Δ * t)| ≤ κ_abs j)
    (hκpos_nn : ∀ j : Fin J, 0 ≤ κ_pos j)
    (hκpos : ∀ j : Fin J, ∀ t ∈ Ioc (t_cuts j.castSucc) (t_cuts j.succ),
      Real.cos (μ * t) * Real.cos (Δ * t) ≤ κ_pos j)
    (hH : ∀ j : Fin J, ∀ t ∈ Ioc (t_cuts j.castSucc) (t_cuts j.succ),
      ∀ w, 0 < w → w ≤ δ ^ 2 → Real.cos (Real.sqrt w * t) ≠ 0 →
        Real.log |Real.cos (Real.sqrt w * t)| / w - lam j * w ≤ H j) :
    let S := ∑ j : ι, u j ^ 4
    let T_b := s_cuts (Fin.last K)
    let M_body := (2 / Real.pi) *
      ((∑ k : Fin K, (1 / 12 : ℝ) * κ_b k *
          (M1_antideriv α_body (s_cuts k.succ) - M1_antideriv α_body (s_cuts k.castSucc))) +
        if T_b < Real.pi / (2 * δ) then
          (1 / 12 : ℝ) * ∫ t in Ioi T_b, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)
        else 0)
    let w_j : Fin J → ℝ := fun j => I_exp (t_cuts j.castSucc) (τ ^ 2) - I_exp (t_cuts j.succ) (τ ^ 2)
    let c_j : Fin J → ℝ := fun j => κ_abs j * w_j j
    let I_exp_tot :=
      (∑ j : Fin J, κ_pos j * w_j j * Real.exp (-(t_cuts j.castSucc ^ 2) / 2)) +
      I_exp (t_cuts (Fin.last J)) (1 + τ ^ 2) + I_exp (t_cuts (Fin.last J)) (τ ^ 2)
    E (fun x => Phi2pt μ Δ τ (radSum u x)) - gaussExpect (Phi2pt μ Δ τ) ≤
      F_cap M_body I_exp_tot c_j lam H S := by
  intro S T_b M_body w_j c_j I_exp_tot
  set T_cut : ℝ := Real.pi / (2 * δ)
  have hTcut : 0 < T_cut := div_pos Real.pi_pos (by positivity)
  set T_max : ℝ := t_cuts (Fin.last J)
  have hTmax_pos : 0 < T_max := hTcut.trans_le ht_end
  set F : ℝ → ℝ := fun t =>
    (Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
      (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))
  rw [E_Phi2pt_sub_gauss u μ Δ hτ]
  -- Integrability of `F` on `Ioi 0`:
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) volume := by
    have hcos_id : ∀ t : ℝ, Real.cos (μ * t) * Real.cos (Δ * t) =
        (1 / 2 : ℝ) * Real.cos ((μ - Δ) * t) + (1 / 2 : ℝ) * Real.cos ((μ + Δ) * t) := fun t => by
      rw [show (μ - Δ) * t = μ * t - Δ * t by ring, show (μ + Δ) * t = μ * t + Δ * t by ring,
        Real.cos_sub, Real.cos_add]; ring
    have hint_m : ∀ m : ℝ, IntegrableOn (fun t : ℝ =>
        (Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) (Ioi (0 : ℝ)) volume := by
      intro m
      have hsum : IntegrableOn (fun t : ℝ =>
          (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (m * t) *
            Real.exp (-(τ ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι) (Ioi (0 : ℝ)) volume :=
        (integrable_finsetSum Finset.univ fun x _ =>
          integrableOn_one_sub_cos_div_sq_mul_exp m hτ (radSum u x)).div_const _
      have hprod : IntegrableOn (fun t : ℝ =>
          ((1 - ∏ j, Real.cos (u j * t)) / t ^ 2) * Real.cos (m * t) *
            Real.exp (-(τ ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
        refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
        dsimp only
        have hpull : (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) *
            Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι =
            E (fun x => 1 - Real.cos (t * radSum u x)) / t ^ 2 *
              Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
          unfold E; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]; ring
        rw [hpull]
        have hrew : (fun x : ι → Bool => 1 - Real.cos (t * radSum u x)) =
            fun x => (1 : ℝ) + (-1 : ℝ) * Real.cos (t * radSum u x) := funext fun x => by ring
        rw [hrew, E_add, E_const, E_smul, E_cos_radSum]
        have hcomm : ∏ j, Real.cos (t * u j) = ∏ j, Real.cos (u j * t) :=
          Finset.prod_congr rfl fun j _ => by rw [mul_comm]
        rw [hcomm]; ring
      have hexp : IntegrableOn (fun t : ℝ =>
          ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) *
            Real.exp (-(τ ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
        have hb : 0 < τ ^ 2 / 2 := by positivity
        have hd : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
            (Ioi (0 : ℝ)) volume :=
          (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by ring_nf)).const_mul
            (1 / 2)).integrableOn
        refine hd.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
          show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
        have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
          have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
        have h1 : |1 - Real.exp (-(t ^ 2) / 2)| / t ^ 2 ≤ 1 / 2 := by
          rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos ht)]; linarith
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1)
          (Real.exp_pos _).le
      exact (hprod.sub hexp).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hsum_m : IntegrableOn (fun t : ℝ =>
        (1 / 2 : ℝ) * ((Real.cos ((μ - Δ) * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) +
        (1 / 2 : ℝ) * ((Real.cos ((μ + Δ) * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)))) (Ioi (0 : ℝ)) volume :=
      ((hint_m (μ - Δ)).const_mul (1 / 2)).add ((hint_m (μ + Δ)).const_mul (1 / 2))
    exact hsum_m.congr_fun
      (fun t _ => by dsimp only [F]; rw [hcos_id t]; ring) measurableSet_Ioi
  -- Split `Ioi 0 = Ioc 0 T_cut ∪ Ioc T_cut T_max ∪ Ioi T_max`:
  have hsplit3 : ∫ t in Ioi (0 : ℝ), F t =
      (∫ t in Ioc 0 T_cut, F t) + (∫ t in Ioc T_cut T_max, F t) + (∫ t in Ioi T_max, F t) := by
    have h1 : Ioi (0 : ℝ) = Ioc 0 T_cut ∪ Ioi T_cut := (Ioc_union_Ioi_eq_Ioi hTcut.le).symm
    have h2 : Ioi T_cut = Ioc T_cut T_max ∪ Ioi T_max := (Ioc_union_Ioi_eq_Ioi ht_end).symm
    rw [h1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi hTcut.le)),
      h2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hTcut.le)))
      (hF_int.mono_set (Ioi_subset_Ioi (hTcut.le.trans ht_end)))]
    ring
  -- Piece 1: Body `[0, T_cut]` bounded by `M_body * S`:
  have hpiece1 : (2 / Real.pi) * ∫ t in Ioc 0 T_cut, F t ≤ M_body * S := by
    have hTb_nn : 0 ≤ T_b := by
      rw [← hs0]
      have hmono_s : ∀ m : Fin (K + 1), s_cuts 0 ≤ s_cuts m := fun m => by
        induction m using Fin.induction with
        | zero => exact le_rfl
        | succ j ihj => exact ihj.trans (hs_mono j)
      exact hmono_s (Fin.last K)
    have hsplit_b : ∫ t in Ioc 0 T_cut, F t =
        (∫ t in Ioc 0 T_b, F t) + (∫ t in Ioc T_b T_cut, F t) := by
      have hunion : Ioc 0 T_cut = Ioc 0 T_b ∪ Ioc T_b T_cut := (Ioc_union_Ioc_eq_Ioc hTb_nn hs_end).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hF_int.mono_set (Ioc_subset_Ioi_self))
        (hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hTb_nn)))]
    have hpt_body : ∀ t ∈ Ioc (0 : ℝ) T_cut, ∀ κ : ℝ, 0 ≤ κ →
        Real.cos (μ * t) * Real.cos (Δ * t) ≤ κ →
        F t ≤ ((1 / 12 : ℝ) * κ * S) * (t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)) := by
      intro t ht κ hκ0 hκ
      obtain ⟨hnn, htele⟩ := s4_body_telescoping u hδ hnorm hcap ht.1.le ht.2
      have hfactor_nn : 0 ≤ (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)) :=
        mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg t)) hnn
      have h1 : F t ≤ κ * ((Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) := by
        dsimp only [F]
        calc (Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
              (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))
            = (Real.cos (μ * t) * Real.cos (Δ * t)) * ((Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
                (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) := by ring
          _ ≤ κ * _ := mul_le_mul_of_nonneg_right hκ hfactor_nn
      have h2 : (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)) ≤
          (1 / 12 : ℝ) * S * (t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)) := by
        have hm := mul_le_mul_of_nonneg_left htele (div_nonneg (Real.exp_pos (-(τ ^ 2 * t ^ 2) / 2)).le (sq_nonneg t))
        refine hm.trans ?_
        have heq : (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
            ((1 / 12 : ℝ) * S * t ^ 4 * Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2) / 2) * t ^ 2)) =
            (1 / 12 : ℝ) * S * (t ^ 2 * Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2 + τ ^ 2) * t ^ 2) / 2)) := by
          have ht0 : t ≠ 0 := ht.1.ne'
          have he : Real.exp (-(τ ^ 2 * t ^ 2) / 2) * Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2) / 2) * t ^ 2) =
              Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2 + τ ^ 2) * t ^ 2) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
                ((1 / 12 : ℝ) * S * t ^ 4 * Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2) / 2) * t ^ 2))
              = (1 / 12 : ℝ) * S * (t ^ 4 / t ^ 2) *
                  (Real.exp (-(τ ^ 2 * t ^ 2) / 2) * Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2) / 2) * t ^ 2)) := by ring
            _ = (1 / 12 : ℝ) * S * (t ^ 2 * Real.exp (-((1 - (3 / 5 : ℝ) * δ ^ 2 + τ ^ 2) * t ^ 2) / 2)) := by
                rw [he]; field_simp [ht0]
        rw [heq]
        have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg t))
          (by positivity)
        nlinarith [sq_nonneg t]
      calc F t ≤ κ * ((1 / 12 : ℝ) * S * (t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hκ0)
        _ = ((1 / 12 : ℝ) * κ * S) * (t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)) := by ring
    have hpanels : ∫ t in Ioc 0 T_b, F t ≤
        (∑ k : Fin K, (1 / 12 : ℝ) * κ_b k *
          (M1_antideriv α_body (s_cuts k.succ) - M1_antideriv α_body (s_cuts k.castSucc))) * S := by
      have hsum_F := setIntegral_Ioc_fin_sum hs_mono (f := F)
        (by rw [hs0]; exact hF_int.mono_set Ioc_subset_Ioi_self)
      rw [hs0] at hsum_F
      rw [hsum_F, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hsk_nn : 0 ≤ s_cuts k.castSucc := by
        rw [← hs0]
        have : ∀ m : Fin (K + 1), s_cuts 0 ≤ s_cuts m := fun m => by
          induction m using Fin.induction with
          | zero => exact le_rfl
          | succ j ihj => exact ihj.trans (hs_mono j)
        exact this k.castSucc
      have hsk_le : s_cuts k.succ ≤ T_cut := by
        have : ∀ m : Fin (K + 1), s_cuts m ≤ s_cuts (Fin.last K) := fun m => by
          induction m using Fin.reverseInduction with
          | last => exact le_rfl
          | cast j ihj => exact (hs_mono j).trans ihj
        exact (this k.succ).trans hs_end
      have hint_k : IntegrableOn F (Ioc (s_cuts k.castSucc) (s_cuts k.succ)) volume :=
        hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hsk_nn))
      have hint_rhs : IntegrableOn (fun t : ℝ => ((1 / 12 : ℝ) * κ_b k * S) *
          (t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)))
          (Ioc (s_cuts k.castSucc) (s_cuts k.succ)) volume :=
        (Continuous.intervalIntegrable (by fun_prop) _ _).1
      calc ∫ t in Ioc (s_cuts k.castSucc) (s_cuts k.succ), F t
          ≤ ∫ t in Ioc (s_cuts k.castSucc) (s_cuts k.succ),
              ((1 / 12 : ℝ) * κ_b k * S) * (t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)) :=
            setIntegral_mono_on hint_k hint_rhs measurableSet_Ioc fun t ht =>
              hpt_body t ⟨hsk_nn.trans_lt ht.1, ht.2.trans hsk_le⟩ (κ_b k) (hκb_nn k) (hκb k t ht)
        _ = ((1 / 12 : ℝ) * κ_b k * S) *
              (M1_antideriv α_body (s_cuts k.succ) - M1_antideriv α_body (s_cuts k.castSucc)) := by
            rw [integral_const_mul, integral_Ioc_sq_mul_exp_neg_sq hα_pos (hs_mono k)]
        _ = (1 / 12 : ℝ) * κ_b k *
              (M1_antideriv α_body (s_cuts k.succ) - M1_antideriv α_body (s_cuts k.castSucc)) * S := by ring
    have hrem : ∫ t in Ioc T_b T_cut, F t ≤
        (if T_b < T_cut then
          (1 / 12 : ℝ) * ∫ t in Ioi T_b, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)
        else 0) * S := by
      split_ifs with hlt
      · have hint_m : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2))
            (Ioi T_b) volume :=
          ((integrable_pow_mul_exp_neg_mul_sq 2 (b := α_body / 2) (by positivity)).congr
            (Eventually.of_forall fun t => by
              dsimp only; rw [show -(α_body / 2) * t ^ 2 = -(α_body * t ^ 2) / 2 by ring])).integrableOn
        have hint_mc : IntegrableOn (fun t : ℝ => ((1 / 12 : ℝ) * 1 * S) *
            (t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2))) (Ioi T_b) volume :=
          hint_m.const_mul _
        have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
        calc ∫ t in Ioc T_b T_cut, F t
            ≤ ∫ t in Ioc T_b T_cut, ((1 / 12 : ℝ) * 1 * S) * (t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)) := by
              refine setIntegral_mono_on
                (hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hTb_nn)))
                (hint_mc.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
              refine hpt_body t ⟨hTb_nn.trans_lt ht.1, ht.2⟩ 1 zero_le_one ?_
              calc Real.cos (μ * t) * Real.cos (Δ * t)
                  ≤ |Real.cos (μ * t) * Real.cos (Δ * t)| := le_abs_self _
                _ = |Real.cos (μ * t)| * |Real.cos (Δ * t)| := abs_mul _ _
                _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                    (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = ((1 / 12 : ℝ) * S) * ∫ t in Ioc T_b T_cut, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2) := by
              rw [integral_const_mul]; ring
          _ ≤ ((1 / 12 : ℝ) * S) * ∫ t in Ioi T_b, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact setIntegral_mono_set hint_m
                (ae_of_all _ fun t => mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)
                (Eventually.of_forall Ioc_subset_Ioi_self)
          _ = (1 / 12 : ℝ) * (∫ t in Ioi T_b, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)) * S := by ring
      · have heq : T_b = T_cut := le_antisymm hs_end (not_lt.mp hlt)
        rw [heq, Set.Ioc_self, setIntegral_empty, zero_mul]
    rw [hsplit_b]
    dsimp only [M_body]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul]
    exact add_le_add hpanels hrem
  -- Piece 2: Tail panels `[T_cut, T_max] ⊆ [t_0, T_max]`:
  have hpiece2 : (2 / Real.pi) * ∫ t in Ioc T_cut T_max, F t ≤
      (∑ j : Fin J, κ_pos j * w_j j * Real.exp (-(t_cuts j.castSucc ^ 2) / 2)) +
      ∑ j : Fin J, c_j j * min 1 (Real.exp (lam j * S + H j)) := by
    have hsplit_t : ∫ t in Ioc (t_cuts 0) T_max, max (F t) 0 =
        ∑ j : Fin J, ∫ t in Ioc (t_cuts j.castSucc) (t_cuts j.succ), max (F t) 0 :=
      setIntegral_Ioc_fin_sum ht_mono
        (((hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht0_pos.le))).sup
          (integrableOn_const (by simp))))
    have hsub_le : ∫ t in Ioc T_cut T_max, F t ≤ ∫ t in Ioc (t_cuts 0) T_max, max (F t) 0 := by
      calc ∫ t in Ioc T_cut T_max, F t
          ≤ ∫ t in Ioc T_cut T_max, max (F t) 0 :=
            setIntegral_mono_on
              (hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hTcut.le)))
              ((hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hTcut.le))).sup
                (integrableOn_const (by simp)))
              measurableSet_Ioc fun t _ => le_max_left _ _
        _ ≤ ∫ t in Ioc (t_cuts 0) T_max, max (F t) 0 :=
            setIntegral_mono_set
              ((hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht0_pos.le))).sup
                (integrableOn_const (by simp)))
              (ae_of_all _ fun t => le_max_right _ _)
              (Eventually.of_forall (Ioc_subset_Ioc_left ht0_le))
    have hper_panel : ∀ j : Fin J,
        (2 / Real.pi) * ∫ t in Ioc (t_cuts j.castSucc) (t_cuts j.succ), max (F t) 0 ≤
        κ_pos j * w_j j * Real.exp (-(t_cuts j.castSucc ^ 2) / 2) +
          c_j j * min 1 (Real.exp (lam j * S + H j)) := by
      intro j
      have htj_pos : 0 < t_cuts j.castSucc := by
        have : ∀ m : Fin (J + 1), t_cuts 0 ≤ t_cuts m := fun m => by
          induction m using Fin.induction with
          | zero => exact le_rfl
          | succ i ihi => exact ihi.trans (ht_mono i)
        exact ht0_pos.trans_le (this j.castSucc)
      have hpt : ∀ t ∈ Ioc (t_cuts j.castSucc) (t_cuts j.succ),
          max (F t) 0 ≤
            (κ_pos j * Real.exp (-(t_cuts j.castSucc ^ 2) / 2) +
              κ_abs j * min 1 (Real.exp (lam j * S + H j))) *
            (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) := by
        intro t ht
        have hbase_nn : 0 ≤ Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2 :=
          div_nonneg (Real.exp_pos _).le (sq_nonneg t)
        have hmin_nn : 0 ≤ min 1 (Real.exp (lam j * S + H j)) :=
          le_min zero_le_one (Real.exp_pos _).le
        refine max_le ?_ (mul_nonneg (add_nonneg (mul_nonneg (hκpos_nn j) (Real.exp_pos _).le)
          (mul_nonneg (hκabs_nn j) hmin_nn)) hbase_nn)
        have hprod_le : |∏ i : ι, Real.cos (u i * t)| ≤ min 1 (Real.exp (lam j * S + H j)) := by
          rw [Finset.abs_prod]
          exact s4_lagrange_prod_cos_le u hnorm rfl hcap (hH j t ht)
        have hterm1 : Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(t ^ 2) / 2) ≤
            κ_pos j * Real.exp (-(t_cuts j.castSucc ^ 2) / 2) := by
          have hexp_le : Real.exp (-(t ^ 2) / 2) ≤ Real.exp (-(t_cuts j.castSucc ^ 2) / 2) :=
            Real.exp_le_exp.mpr (by nlinarith [ht.1, htj_pos])
          calc Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(t ^ 2) / 2)
              ≤ κ_pos j * Real.exp (-(t ^ 2) / 2) :=
                mul_le_mul_of_nonneg_right (hκpos j t ht) (Real.exp_pos _).le
            _ ≤ κ_pos j * Real.exp (-(t_cuts j.castSucc ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left hexp_le (hκpos_nn j)
        have hterm2 : -(Real.cos (μ * t) * Real.cos (Δ * t) * ∏ i : ι, Real.cos (u i * t)) ≤
            κ_abs j * min 1 (Real.exp (lam j * S + H j)) := by
          calc -(Real.cos (μ * t) * Real.cos (Δ * t) * ∏ i : ι, Real.cos (u i * t))
              ≤ |Real.cos (μ * t) * Real.cos (Δ * t) * ∏ i : ι, Real.cos (u i * t)| := neg_le_abs _
            _ = |Real.cos (μ * t) * Real.cos (Δ * t)| * |∏ i : ι, Real.cos (u i * t)| := abs_mul _ _
            _ ≤ κ_abs j * min 1 (Real.exp (lam j * S + H j)) :=
                mul_le_mul (hκabs j t ht) hprod_le (abs_nonneg _) (hκabs_nn j)
        dsimp only [F]
        calc (Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
              (Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t))
            = (Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(t ^ 2) / 2) +
                -(Real.cos (μ * t) * Real.cos (Δ * t) * ∏ i, Real.cos (u i * t))) *
              (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) hbase_nn
      have hint_base : IntegrableOn (fun t : ℝ => Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2)
          (Ioc (t_cuts j.castSucc) (t_cuts j.succ)) volume :=
        (integrableOn_exp_div_sq htj_pos (sq_pos_of_pos hτ)).mono_set Ioc_subset_Ioi_self
      have hmono := setIntegral_mono_on
        ((hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi htj_pos.le))).sup
          (integrableOn_const (by simp)))
        (hint_base.const_mul _) measurableSet_Ioc hpt
      rw [integral_const_mul] at hmono
      change ∫ t in Ioc (t_cuts j.castSucc) (t_cuts j.succ), max (F t) 0 ≤ _ at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
      have hwj : w_j j = (2 / Real.pi) * ∫ t in Ioc (t_cuts j.castSucc) (t_cuts j.succ),
          Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2 :=
        I_exp_sub_I_exp htj_pos (ht_mono j) (sq_pos_of_pos hτ)
      dsimp only [c_j]
      rw [hwj]
      linarith [show (2 / Real.pi) * ((κ_pos j * Real.exp (-(t_cuts j.castSucc ^ 2) / 2) +
          κ_abs j * min 1 (Real.exp (lam j * S + H j))) *
          ∫ t in Ioc (t_cuts j.castSucc) (t_cuts j.succ), Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) =
        κ_pos j * ((2 / Real.pi) * ∫ t in Ioc (t_cuts j.castSucc) (t_cuts j.succ),
          Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) * Real.exp (-(t_cuts j.castSucc ^ 2) / 2) +
        κ_abs j * ((2 / Real.pi) * ∫ t in Ioc (t_cuts j.castSucc) (t_cuts j.succ),
          Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) * min 1 (Real.exp (lam j * S + H j)) by ring]
    calc (2 / Real.pi) * ∫ t in Ioc T_cut T_max, F t
        ≤ (2 / Real.pi) * ∫ t in Ioc (t_cuts 0) T_max, max (F t) 0 :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = ∑ j : Fin J, (2 / Real.pi) * ∫ t in Ioc (t_cuts j.castSucc) (t_cuts j.succ), max (F t) 0 := by
          rw [hsplit_t, Finset.mul_sum]
      _ ≤ ∑ j : Fin J, (κ_pos j * w_j j * Real.exp (-(t_cuts j.castSucc ^ 2) / 2) +
            c_j j * min 1 (Real.exp (lam j * S + H j))) :=
          Finset.sum_le_sum fun j _ => hper_panel j
      _ = _ := Finset.sum_add_distrib
  -- Piece 3: Remainder `[T_max, ∞)` bounded by `I_exp(T_max, 1 + τ²) + I_exp(T_max, τ²)`:
  have hpiece3 : (2 / Real.pi) * ∫ t in Ioi T_max, F t ≤
      I_exp T_max (1 + τ ^ 2) + I_exp T_max (τ ^ 2) := by
    have hpt : ∀ t ∈ Ioi T_max, F t ≤
        Real.exp (-((1 + τ ^ 2) * t ^ 2) / 2) / t ^ 2 + Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2 := by
      intro t _
      have hcc : |Real.cos (μ * t) * Real.cos (Δ * t)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      have hprod : |∏ i : ι, Real.cos (u i * t)| ≤ 1 := by
        rw [Finset.abs_prod]
        calc ∏ i : ι, |Real.cos (u i * t)| ≤ ∏ _i : ι, (1 : ℝ) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
          _ = 1 := Finset.prod_const_one
      have hdiff : |Real.exp (-(t ^ 2) / 2) - ∏ i : ι, Real.cos (u i * t)| ≤
          Real.exp (-(t ^ 2) / 2) + 1 := by
        calc |Real.exp (-(t ^ 2) / 2) - ∏ i : ι, Real.cos (u i * t)|
            ≤ |Real.exp (-(t ^ 2) / 2)| + |∏ i : ι, Real.cos (u i * t)| := abs_sub _ _
          _ = Real.exp (-(t ^ 2) / 2) + |∏ i : ι, Real.cos (u i * t)| := by rw [abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp (-(t ^ 2) / 2) + 1 := add_le_add_right hprod _
      dsimp only [F]
      calc (Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
            (Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t))
          ≤ |(Real.cos (μ * t) * Real.cos (Δ * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
              (Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t))| := le_abs_self _
        _ = |Real.cos (μ * t) * Real.cos (Δ * t)| * (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
              |Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t)| := by
            rw [abs_mul, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg t)]; ring
        _ ≤ 1 * (Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) * (Real.exp (-(t ^ 2) / 2) + 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hcc (div_nonneg (Real.exp_pos _).le (sq_nonneg t)))
              hdiff (abs_nonneg _) (by positivity)
        _ = Real.exp (-((1 + τ ^ 2) * t ^ 2) / 2) / t ^ 2 + Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2 := by
            rw [one_mul, mul_add, mul_one, div_mul_eq_mul_div, ← Real.exp_add]
            congr 3; ring
    have hint1 := integrableOn_exp_div_sq hTmax_pos (by positivity : 0 < 1 + τ ^ 2)
    have hint2 := integrableOn_exp_div_sq hTmax_pos (sq_pos_of_pos hτ)
    have hint12 : IntegrableOn (fun t : ℝ =>
        Real.exp (-((1 + τ ^ 2) * t ^ 2) / 2) / t ^ 2 + Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2)
        (Ioi T_max) volume := hint1.add hint2
    have hmono := setIntegral_mono_on (hF_int.mono_set (Ioi_subset_Ioi hTmax_pos.le))
      hint12 measurableSet_Ioi hpt
    rw [integral_add hint1 hint2] at hmono
    unfold I_exp
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  rw [hsplit3, mul_add, mul_add]
  unfold F_cap
  dsimp only [I_exp_tot]
  linarith

/-! ## 4. Convex Majorant `F̃(S)` Secant Inversion, Minority-Fiber Cancellation, and `x̃_V` Absorption -/

/-- `F_cap` is monotone nondecreasing in `S` whenever `M_body ≥ 0`, `c_j ≥ 0`, `lam_j ≥ 0`. -/
theorem F_cap_monotone {J : ℕ} {M_body I_exp_tot : ℝ} {c lam H : Fin J → ℝ}
    (hM : 0 ≤ M_body) (hc : ∀ j, 0 ≤ c j) (hlam : ∀ j, 0 ≤ lam j) :
    Monotone (F_cap M_body I_exp_tot c lam H) := by
  intro S₁ S₂ h12
  unfold F_cap
  refine add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left h12 hM) I_exp_tot) ?_
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hc j)
  exact min_le_min_left 1 (Real.exp_le_exp.mpr (by nlinarith [hlam j]))

/-- Box exclusion via monotonicity of `F_cap`: if `lhs_min ≤ F_cap S`, `S ≤ S_cap`, and
`F_cap S_cap < lhs_min`, contradiction! -/
theorem s4_box_exclusion {J : ℕ} {M_body I_exp_tot S S_cap lhs_min : ℝ} {c lam H : Fin J → ℝ}
    (hM : 0 ≤ M_body) (hc : ∀ j, 0 ≤ c j) (hlam : ∀ j, 0 ≤ lam j)
    (hS : S ≤ S_cap) (hlhs : lhs_min ≤ F_cap M_body I_exp_tot c lam H S)
    (hexcl : F_cap M_body I_exp_tot c lam H S_cap < lhs_min) : False := by
  have hle := F_cap_monotone (I_exp_tot := I_exp_tot) (H := H) hM hc hlam hS
  linarith

/-- Convex majorant `F̃(S)` anchored at `S₀` (Section 4.3, eq. (2124)):
capped terms (`lam_j S₀ + H_j ≥ 0`) become constants `c_j`, remaining terms become
uncapped convex exponentials `c_j exp(lam_j S + H_j)`. -/
noncomputable def F_tilde {J : ℕ} (M_body I_exp_tot S₀ : ℝ) (c lam H : Fin J → ℝ) (S : ℝ) : ℝ :=
  M_body * S + I_exp_tot +
    ∑ j : Fin J, if 0 ≤ lam j * S₀ + H j then c j else c j * Real.exp (lam j * S + H j)

lemma F_cap_le_F_tilde {J : ℕ} {M_body I_exp_tot S₀ : ℝ} {c lam H : Fin J → ℝ}
    (hc : ∀ j, 0 ≤ c j) (S : ℝ) :
    F_cap M_body I_exp_tot c lam H S ≤ F_tilde M_body I_exp_tot S₀ c lam H S := by
  unfold F_cap F_tilde
  refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) (M_body * S + I_exp_tot)
  split_ifs
  · exact mul_le_of_le_one_right (hc j) (min_le_left _ _)
  · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hc j)

lemma F_tilde_at_S0 {J : ℕ} (M_body I_exp_tot S₀ : ℝ) (c lam H : Fin J → ℝ) :
    F_tilde M_body I_exp_tot S₀ c lam H S₀ = F_cap M_body I_exp_tot c lam H S₀ := by
  unfold F_tilde F_cap
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [min_eq_left (Real.one_le_exp h), mul_one]
  · rw [min_eq_right (Real.exp_le_one_iff.mpr (le_of_not_ge h))]

lemma convexOn_F_tilde {J : ℕ} (M_body I_exp_tot S₀ : ℝ) {c lam H : Fin J → ℝ}
    (hc : ∀ j, 0 ≤ c j) :
    ConvexOn ℝ univ (F_tilde M_body I_exp_tot S₀ c lam H) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold F_tilde
  simp only [smul_eq_mul]
  have hlin : M_body * (a * x + b * y) + I_exp_tot =
      a * (M_body * x + I_exp_tot) + b * (M_body * y + I_exp_tot) := by
    calc M_body * (a * x + b * y) + I_exp_tot
        = M_body * (a * x + b * y) + (a + b) * I_exp_tot := by rw [hab, one_mul]
      _ = a * (M_body * x + I_exp_tot) + b * (M_body * y + I_exp_tot) := by ring
  have hsum : ∑ j : Fin J, (if 0 ≤ lam j * S₀ + H j then c j else c j * Real.exp (lam j * (a * x + b * y) + H j)) ≤
      a * ∑ j : Fin J, (if 0 ≤ lam j * S₀ + H j then c j else c j * Real.exp (lam j * x + H j)) +
      b * ∑ j : Fin J, (if 0 ≤ lam j * S₀ + H j then c j else c j * Real.exp (lam j * y + H j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · exact le_of_eq (by
        calc c j = (a + b) * c j := by rw [hab, one_mul]
          _ = a * c j + b * c j := by ring)
    · have harg : lam j * (a * x + b * y) + H j = a * (lam j * x + H j) + b * (lam j * y + H j) := by
        calc lam j * (a * x + b * y) + H j = lam j * (a * x + b * y) + (a + b) * H j := by rw [hab, one_mul]
          _ = a * (lam j * x + H j) + b * (lam j * y + H j) := by ring
      have hexp : Real.exp (lam j * (a * x + b * y) + H j) ≤
          a * Real.exp (lam j * x + H j) + b * Real.exp (lam j * y + H j) := by
        simpa [smul_eq_mul, harg] using convexOn_exp.2 (mem_univ (lam j * x + H j))
          (mem_univ (lam j * y + H j)) ha hb hab
      have hmul := mul_le_mul_of_nonneg_left hexp (hc j)
      linarith
  linarith

/-- **Convex Majorant Secant Inversion Soundness (Section 4.3, items (ii)–(iii)):**
given `S₀ ∈ [0, S_cap]`, `S₁ ∈ (S₀, S_cap]`, `F₀ ≥ F_cap(S₀)` with `F₀ < lhs_min`,
`C_sec ≥ (F̃(S₁) - F̃(S₀)) / (S₁ - S₀) > 0`, and EITHER `S₁ = S_cap` OR the explicit endpoint
post-check `F₀ + C_sec (S₁ - S₀) ≥ lhs_max`:
for every feasible `(β, v, S)` in `[B_lo, B_hi] × [v_min, v_max]` with `S ≤ S_cap` and
`√v - μ(1 - β) - G_hi ≤ F_cap(S)`:
1. `S₀ ≤ S`, and
2. `v² S ≥ (v² √v - K₀ v²) / C_sec + (μ v_min² / C_sec) (β - B_lo)`
   where `K₀ = μ(1 - B_lo) + G_hi + F₀ - C_sec S₀`. -/
theorem secant_inversion_sound {J : ℕ} {M_body I_exp_tot μ G_hi B_lo v_min β v S S₀ S₁ S_cap F₀ C_sec lhs_max : ℝ}
    {c lam H : Fin J → ℝ}
    (hM : 0 ≤ M_body) (hc : ∀ j, 0 ≤ c j) (hlam : ∀ j, 0 ≤ lam j)
    (hμ : 0 ≤ μ) (hvmin : 0 < v_min) (hBlo : B_lo ≤ β) (hvlo : v_min ≤ v)
    (hS_cap : S ≤ S_cap) (hS01 : S₀ < S₁) (hS1_cap : S₁ ≤ S_cap)
    (hF0 : F_cap M_body I_exp_tot c lam H S₀ ≤ F₀)
    (hF0_lt : F₀ < Real.sqrt v_min - μ * (1 - B_lo) - G_hi)
    (hC_pos : 0 < C_sec)
    (hC_sec : (F_tilde M_body I_exp_tot S₀ c lam H S₁ - F_tilde M_body I_exp_tot S₀ c lam H S₀) / (S₁ - S₀) ≤ C_sec)
    (hlhs_le : Real.sqrt v - μ * (1 - β) - G_hi ≤ F_cap M_body I_exp_tot c lam H S)
    (hlhs_max : Real.sqrt v - μ * (1 - β) - G_hi ≤ lhs_max)
    (hpost : S₁ = S_cap ∨ lhs_max ≤ F₀ + C_sec * (S₁ - S₀)) :
    let K₀ := μ * (1 - B_lo) + G_hi + F₀ - C_sec * S₀
    S₀ ≤ S ∧ (v ^ 2 * Real.sqrt v - K₀ * v ^ 2) / C_sec + (μ * v_min ^ 2 / C_sec) * (β - B_lo) ≤ v ^ 2 * S := by
  intro K₀
  have hv_pos : 0 < v := hvmin.trans_le hvlo
  have hsqrt_mono : Real.sqrt v_min ≤ Real.sqrt v := Real.sqrt_le_sqrt hvlo
  have hF0_lt_lhs : F₀ < Real.sqrt v - μ * (1 - β) - G_hi := by nlinarith
  have hS0_le : S₀ ≤ S := by
    by_contra hlt
    push Not at hlt
    have hmono := F_cap_monotone (I_exp_tot := I_exp_tot) (H := H) hM hc hlam hlt.le
    linarith
  refine ⟨hS0_le, ?_⟩
  -- Key secant bound: `Real.sqrt v - μ(1 - β) - G_hi ≤ F₀ + C_sec * (S - S₀)`:
  have hsec : Real.sqrt v - μ * (1 - β) - G_hi ≤ F₀ + C_sec * (S - S₀) := by
    rcases le_or_gt S S₁ with hle1 | hgt1
    · -- On `[S₀, S₁]` by convexity of `F̃`:
      set θ : ℝ := (S - S₀) / (S₁ - S₀)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hS0_le) (sub_pos.mpr hS01).le
      have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hS01)).mpr (by linarith)
      have hcomb : (1 - θ) * S₀ + θ * S₁ = S := by
        dsimp [θ]; field_simp [(sub_pos.mpr hS01).ne']; ring
      have hconv := (convexOn_F_tilde M_body I_exp_tot S₀ (lam := lam) (H := H) hc).2
        (mem_univ S₀) (mem_univ S₁) (sub_nonneg.mpr hθ1) hθ0 (by ring)
      simp only [smul_eq_mul, hcomb] at hconv
      have hFt_le : F_tilde M_body I_exp_tot S₀ c lam H S ≤
          F_tilde M_body I_exp_tot S₀ c lam H S₀ + C_sec * (S - S₀) := by
        have hslope : F_tilde M_body I_exp_tot S₀ c lam H S₁ - F_tilde M_body I_exp_tot S₀ c lam H S₀ ≤
            C_sec * (S₁ - S₀) := (div_le_iff₀ (sub_pos.mpr hS01)).mp hC_sec
        have h1 : (1 - θ) * F_tilde M_body I_exp_tot S₀ c lam H S₀ +
            θ * F_tilde M_body I_exp_tot S₀ c lam H S₁ =
            F_tilde M_body I_exp_tot S₀ c lam H S₀ +
              θ * (F_tilde M_body I_exp_tot S₀ c lam H S₁ - F_tilde M_body I_exp_tot S₀ c lam H S₀) := by ring
        rw [h1] at hconv
        have h2 : θ * (F_tilde M_body I_exp_tot S₀ c lam H S₁ - F_tilde M_body I_exp_tot S₀ c lam H S₀) ≤
            θ * (C_sec * (S₁ - S₀)) := mul_le_mul_of_nonneg_left hslope hθ0
        have h3 : θ * (C_sec * (S₁ - S₀)) = C_sec * (S - S₀) := by
          dsimp [θ]; field_simp [(sub_pos.mpr hS01).ne']
        linarith
      have hle_ft := F_cap_le_F_tilde (M_body := M_body) (I_exp_tot := I_exp_tot) (S₀ := S₀) (H := H) (lam := lam) hc S
      rw [F_tilde_at_S0] at hFt_le
      linarith
    · -- On `(S₁, S_cap]` (only possible when `S₁ < S_cap`, covered by endpoint post-check):
      rcases hpost with rfl | hpc
      · linarith
      · nlinarith
  -- Rearrange into `v² S ≥ (v² √v - K₀ v²) / C_sec + (μ v_min² / C_sec) (β - B_lo)`:
  have h1 : Real.sqrt v - K₀ + μ * (β - B_lo) ≤ C_sec * S := by dsimp [K₀]; linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg v)
  have hvsq : v_min ^ 2 ≤ v ^ 2 := by nlinarith
  have hβ_term : μ * v_min ^ 2 * (β - B_lo) ≤ v ^ 2 * (μ * (β - B_lo)) := by
    have : 0 ≤ μ * (β - B_lo) := mul_nonneg hμ (sub_nonneg.mpr hBlo)
    nlinarith
  have hnum : (v ^ 2 * Real.sqrt v - K₀ * v ^ 2) + μ * v_min ^ 2 * (β - B_lo) ≤ C_sec * (v ^ 2 * S) := by
    nlinarith
  have hdiv := (div_le_iff₀ hC_pos).mpr (by linarith : (v ^ 2 * Real.sqrt v - K₀ * v ^ 2) +
      μ * v_min ^ 2 * (β - B_lo) ≤ v ^ 2 * S * C_sec)
  calc (v ^ 2 * Real.sqrt v - K₀ * v ^ 2) / C_sec + (μ * v_min ^ 2 / C_sec) * (β - B_lo)
      = ((v ^ 2 * Real.sqrt v - K₀ * v ^ 2) + μ * v_min ^ 2 * (β - B_lo)) / C_sec := by ring
    _ ≤ v ^ 2 * S := hdiv

/-- **Minority-Fiber Factor-of-2 Cancellation (Section 4.3, eq. (2182)):**
For the positive minority fiber `h_+(z) = (1 - (c + d))/2 ∈ {0, 1}` with `E[h_+] = (1 - β)/2`
and normalized fiber linear part `W_+ = radSum fibCoeffPos / √v_+` (`v_+ > 0`):
`√v_+ ≤ (1 - β) μ + E[Φ_{μ,Δ,τ}(W_+)]`. -/
theorem minority_fiber_factor2_cancel_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {μ Δ τ : ℝ} (hv : 0 < S.vPos) :
    let W : (ι → Bool) → ℝ := fun z => radSum S.fibCoeffPos z / Real.sqrt S.vPos
    Real.sqrt S.vPos ≤ (1 - S.β) * μ + E (fun z => Phi2pt μ Δ τ (W z)) := by
  intro W
  have hsv : 0 < Real.sqrt S.vPos := Real.sqrt_pos.mpr hv
  have hsv2 : Real.sqrt S.vPos ^ 2 = S.vPos := Real.sq_sqrt hv.le
  -- `2 E[h_+ (-W)] = √v_+`:
  have hcorr : 2 * E (fun z => S.hPos z * (-W z)) = Real.sqrt S.vPos := by
    have h1 : E (fun z => S.hPos z * radSum S.fibCoeffPos z) = -(S.vPos / 2) := by
      unfold radSum
      have hrew : (fun z => S.hPos z * ∑ j : ι, S.fibCoeffPos j * sgn (z j)) =
          fun z => ∑ j : ι, S.fibCoeffPos j * (S.hPos z * chi {j} z) := by
        funext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [chi_singleton]; ring
      rw [hrew, E_sum]
      have hsum : ∑ j : ι, E (fun z => S.fibCoeffPos j * (S.hPos z * chi {j} z)) =
          -(1 / 2 : ℝ) * ∑ j : ι, S.fibCoeffPos j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [E_smul]; change S.fibCoeffPos j * fc S.hPos {j} = _
        rw [S.fc_hPos_singleton j]; unfold FourierSection.fibCoeffPos; ring
      rw [hsum]
      have hvsq : ∑ j : ι, S.fibCoeffPos j ^ 2 = S.vPos := S.sum_fibCoeffPos_sq
      rw [hvsq]; ring
    have hrew : (fun z => S.hPos z * (-W z)) =
        fun z => (-(1 / Real.sqrt S.vPos)) * (S.hPos z * radSum S.fibCoeffPos z) := by
      funext z; dsimp [W]; ring
    rw [hrew, E_smul, h1]
    field_simp [hsv.ne']; linarith [hsv2]
  -- One-sided NP: for every `m : ℝ`, `2 E[h_+ (-W)] ≤ 2 E[h_+] m + E[symPosPartGauss m τ W]`:
  have hone : ∀ m : ℝ, 2 * E (fun z => S.hPos z * (-W z)) ≤
      (1 - S.β) * m + E (fun z => symPosPartGauss m τ (W z)) := by
    intro m
    have hpt : ∀ z : ι → Bool, S.hPos z * (-W z) ≤
        S.hPos z * m + gaussExpect (fun u => posPart (-W z - (m + τ * u))) := by
      intro z
      have hint_id : Integrable (fun u : ℝ => u * stdNormalPdf u) :=
        (integrable_pow_mul_stdNormalPdf 1).congr (Eventually.of_forall fun u => by dsimp only; ring)
      have hnp : ∀ u : ℝ, S.hPos z * (-W z) ≤ S.hPos z * (m + τ * u) + posPart (-W z - (m + τ * u)) := by
        intro u; unfold posPart
        rcases S.hPos_vals z with h | h <;> rw [h]
        · simp
        · simp only [one_mul]; linarith [le_max_left (-W z - (m + τ * u)) 0]
      have hint_M : Integrable (fun u : ℝ => (S.hPos z * (m + τ * u)) * stdNormalPdf u) := by
        have ha := integrable_stdNormalPdf.const_mul (S.hPos z * m)
        have hb := hint_id.const_mul (S.hPos z * τ)
        exact (ha.add hb).congr (Eventually.of_forall fun u => by dsimp only [Pi.add_apply]; ring)
      have hint_P : Integrable (fun u : ℝ => posPart (-W z - (m + τ * u)) * stdNormalPdf u) :=
        (integrable_posPart_affine_mul_stdNormalPdf (-W z - m) (-τ)).congr
          (Eventually.of_forall fun u => by dsimp only; congr 2; ring)
      have hmono : gaussExpect (fun _ => S.hPos z * (-W z)) ≤
          gaussExpect (fun u => S.hPos z * (m + τ * u) + posPart (-W z - (m + τ * u))) := by
        unfold gaussExpect
        refine integral_mono (integrable_stdNormalPdf.const_mul _) (by
          have hrew : (fun u : ℝ => (S.hPos z * (m + τ * u) + posPart (-W z - (m + τ * u))) * stdNormalPdf u) =
              fun u => (S.hPos z * (m + τ * u)) * stdNormalPdf u +
                posPart (-W z - (m + τ * u)) * stdNormalPdf u := funext fun u => by ring
          rw [hrew]; exact hint_M.add hint_P) fun u =>
            mul_le_mul_of_nonneg_right (hnp u) (stdNormalPdf_nonneg u)
      rw [gaussExpect_const] at hmono
      have hsp : gaussExpect (fun u => S.hPos z * (m + τ * u) + posPart (-W z - (m + τ * u))) =
          S.hPos z * m + gaussExpect (fun u => posPart (-W z - (m + τ * u))) := by
        unfold gaussExpect
        have hrew : (fun u : ℝ => (S.hPos z * (m + τ * u) + posPart (-W z - (m + τ * u))) * stdNormalPdf u) =
            fun u => (S.hPos z * (m + τ * u)) * stdNormalPdf u +
              posPart (-W z - (m + τ * u)) * stdNormalPdf u := funext fun u => by ring
        rw [hrew, integral_add hint_M hint_P]; congr 1
        have hM2 : (fun u : ℝ => (S.hPos z * (m + τ * u)) * stdNormalPdf u) =
            fun u => (S.hPos z * m) * stdNormalPdf u + (S.hPos z * τ) * (u * stdNormalPdf u) :=
          funext fun u => by ring
        rw [hM2, integral_add (integrable_stdNormalPdf.const_mul _) (hint_id.const_mul _),
          integral_const_mul, integral_const_mul, integral_stdNormalPdf]
        have hz0 : ∫ a : ℝ, a * stdNormalPdf a = 0 := gaussExpect_id
        rw [hz0]; ring
      linarith
    have hE := E_mono hpt
    have hE_rhs : E (fun z => S.hPos z * m + gaussExpect (fun u => posPart (-W z - (m + τ * u)))) =
        ((1 - S.β) / 2) * m + E (fun z => gaussExpect (fun u => posPart (-W z - (m + τ * u)))) := by
      have hrew : (fun z => S.hPos z * m + gaussExpect (fun u => posPart (-W z - (m + τ * u)))) =
          fun z => m * S.hPos z + gaussExpect (fun u => posPart (-W z - (m + τ * u))) :=
        funext fun z => by ring
      rw [hrew, E_add, E_smul, S.E_hPos]; ring
    -- Distribution symmetry `W(!z) = -W(z)` cancels the factor of `2`!
    have hsym_W : E (fun z => gaussExpect (fun u => posPart (W z - (m + τ * u)))) =
        E (fun z => gaussExpect (fun u => posPart (-W z - (m + τ * u)))) := by
      rw [← E_comp_not (fun z => gaussExpect (fun u => posPart (W z - (m + τ * u))))]
      congr 1; funext z
      have hWneg : W (fun i => !z i) = -W z := by
        dsimp [W]; unfold radSum
        have : ∑ j : ι, S.fibCoeffPos j * sgn (!z j) = -(∑ j : ι, S.fibCoeffPos j * sgn (z j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by cases z j <;> simp [sgn]
        rw [this, neg_div]
      rw [hWneg]
    have hsum_sym : E (fun z => symPosPartGauss m τ (W z)) =
        2 * E (fun z => gaussExpect (fun u => posPart (-W z - (m + τ * u)))) := by
      have hpt_s : ∀ z, symPosPartGauss m τ (W z) =
          gaussExpect (fun u => posPart (W z - (m + τ * u))) +
          gaussExpect (fun u => posPart (-W z - (m + τ * u))) := fun z => by
        unfold symPosPartGauss gaussExpect
        have hrew : (fun u : ℝ => (posPart (W z - (m + τ * u)) + posPart (-W z - (m + τ * u))) * stdNormalPdf u) =
            fun u => posPart (W z - (m + τ * u)) * stdNormalPdf u +
              posPart (-W z - (m + τ * u)) * stdNormalPdf u := funext fun u => by ring
        rw [hrew, integral_add
          ((integrable_posPart_affine_mul_stdNormalPdf (W z - m) (-τ)).congr
            (Eventually.of_forall fun u => by dsimp only; congr 2; ring))
          ((integrable_posPart_affine_mul_stdNormalPdf (-W z - m) (-τ)).congr
            (Eventually.of_forall fun u => by dsimp only; congr 2; ring))]
      simp_rw [hpt_s, E_add, hsym_W]; ring
    linarith
  have hA := hone (μ - Δ)
  have hB := hone (μ + Δ)
  have hPhi : E (fun z => Phi2pt μ Δ τ (W z)) =
      (1 / 2 : ℝ) * E (fun z => symPosPartGauss (μ - Δ) τ (W z)) +
      (1 / 2 : ℝ) * E (fun z => symPosPartGauss (μ + Δ) τ (W z)) := by
    unfold Phi2pt; rw [E_add, E_smul, E_smul]
  linarith

/-- Symmetric minority-fiber cancellation for the negative fiber `h_-(z) = (1 + (c - d))/2 ∈ {0, 1}`. -/
theorem minority_fiber_factor2_cancel_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {μ Δ τ : ℝ} (hv : 0 < S.vNeg) :
    let W : (ι → Bool) → ℝ := fun z => radSum S.fibCoeffNeg z / Real.sqrt S.vNeg
    Real.sqrt S.vNeg ≤ (1 - S.β) * μ + E (fun z => Phi2pt μ Δ τ (W z)) := by
  intro W
  have hsv : 0 < Real.sqrt S.vNeg := Real.sqrt_pos.mpr hv
  have hsv2 : Real.sqrt S.vNeg ^ 2 = S.vNeg := Real.sq_sqrt hv.le
  have hcorr : 2 * E (fun z => S.hNeg z * W z) = Real.sqrt S.vNeg := by
    have h1 : E (fun z => S.hNeg z * radSum S.fibCoeffNeg z) = S.vNeg / 2 := by
      unfold radSum
      have hrew : (fun z => S.hNeg z * ∑ j : ι, S.fibCoeffNeg j * sgn (z j)) =
          fun z => ∑ j : ι, S.fibCoeffNeg j * (S.hNeg z * chi {j} z) := by
        funext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [chi_singleton]; ring
      rw [hrew, E_sum]
      have hsum : ∑ j : ι, E (fun z => S.fibCoeffNeg j * (S.hNeg z * chi {j} z)) =
          (1 / 2 : ℝ) * ∑ j : ι, S.fibCoeffNeg j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [E_smul]; change S.fibCoeffNeg j * fc S.hNeg {j} = _
        rw [S.fc_hNeg_singleton j]; unfold FourierSection.fibCoeffNeg; ring
      rw [hsum]
      have hvsq : ∑ j : ι, S.fibCoeffNeg j ^ 2 = S.vNeg := S.sum_fibCoeffNeg_sq
      rw [hvsq]; ring
    have hrew : (fun z => S.hNeg z * W z) =
        fun z => (1 / Real.sqrt S.vNeg) * (S.hNeg z * radSum S.fibCoeffNeg z) := by
      funext z; dsimp [W]; ring
    rw [hrew, E_smul, h1]
    field_simp [hsv.ne']; linarith [hsv2]
  have hone : ∀ m : ℝ, 2 * E (fun z => S.hNeg z * W z) ≤
      (1 - S.β) * m + E (fun z => symPosPartGauss m τ (W z)) := by
    intro m
    have hpt : ∀ z : ι → Bool, S.hNeg z * W z ≤
        S.hNeg z * m + gaussExpect (fun u => posPart (W z - (m + τ * u))) := by
      intro z
      have hint_id : Integrable (fun u : ℝ => u * stdNormalPdf u) :=
        (integrable_pow_mul_stdNormalPdf 1).congr (Eventually.of_forall fun u => by dsimp only; ring)
      have hnp : ∀ u : ℝ, S.hNeg z * W z ≤ S.hNeg z * (m + τ * u) + posPart (W z - (m + τ * u)) := by
        intro u; unfold posPart
        rcases S.hNeg_vals z with h | h <;> rw [h]
        · simp
        · simp only [one_mul]; linarith [le_max_left (W z - (m + τ * u)) 0]
      have hint_M : Integrable (fun u : ℝ => (S.hNeg z * (m + τ * u)) * stdNormalPdf u) := by
        have ha := integrable_stdNormalPdf.const_mul (S.hNeg z * m)
        have hb := hint_id.const_mul (S.hNeg z * τ)
        exact (ha.add hb).congr (Eventually.of_forall fun u => by dsimp only [Pi.add_apply]; ring)
      have hint_P : Integrable (fun u : ℝ => posPart (W z - (m + τ * u)) * stdNormalPdf u) :=
        (integrable_posPart_affine_mul_stdNormalPdf (W z - m) (-τ)).congr
          (Eventually.of_forall fun u => by dsimp only; congr 2; ring)
      have hmono : gaussExpect (fun _ => S.hNeg z * W z) ≤
          gaussExpect (fun u => S.hNeg z * (m + τ * u) + posPart (W z - (m + τ * u))) := by
        unfold gaussExpect
        refine integral_mono (integrable_stdNormalPdf.const_mul _) (by
          have hrew : (fun u : ℝ => (S.hNeg z * (m + τ * u) + posPart (W z - (m + τ * u))) * stdNormalPdf u) =
              fun u => (S.hNeg z * (m + τ * u)) * stdNormalPdf u +
                posPart (W z - (m + τ * u)) * stdNormalPdf u := funext fun u => by ring
          rw [hrew]; exact hint_M.add hint_P) fun u =>
            mul_le_mul_of_nonneg_right (hnp u) (stdNormalPdf_nonneg u)
      rw [gaussExpect_const] at hmono
      have hsp : gaussExpect (fun u => S.hNeg z * (m + τ * u) + posPart (W z - (m + τ * u))) =
          S.hNeg z * m + gaussExpect (fun u => posPart (W z - (m + τ * u))) := by
        unfold gaussExpect
        have hrew : (fun u : ℝ => (S.hNeg z * (m + τ * u) + posPart (W z - (m + τ * u))) * stdNormalPdf u) =
            fun u => (S.hNeg z * (m + τ * u)) * stdNormalPdf u +
              posPart (W z - (m + τ * u)) * stdNormalPdf u := funext fun u => by ring
        rw [hrew, integral_add hint_M hint_P]; congr 1
        have hM2 : (fun u : ℝ => (S.hNeg z * (m + τ * u)) * stdNormalPdf u) =
            fun u => (S.hNeg z * m) * stdNormalPdf u + (S.hNeg z * τ) * (u * stdNormalPdf u) :=
          funext fun u => by ring
        rw [hM2, integral_add (integrable_stdNormalPdf.const_mul _) (hint_id.const_mul _),
          integral_const_mul, integral_const_mul, integral_stdNormalPdf]
        have hz0 : ∫ a : ℝ, a * stdNormalPdf a = 0 := gaussExpect_id
        rw [hz0]; ring
      linarith
    have hE := E_mono hpt
    have hE_rhs : E (fun z => S.hNeg z * m + gaussExpect (fun u => posPart (W z - (m + τ * u)))) =
        ((1 - S.β) / 2) * m + E (fun z => gaussExpect (fun u => posPart (W z - (m + τ * u)))) := by
      have hrew : (fun z => S.hNeg z * m + gaussExpect (fun u => posPart (W z - (m + τ * u)))) =
          fun z => m * S.hNeg z + gaussExpect (fun u => posPart (W z - (m + τ * u))) :=
        funext fun z => by ring
      rw [hrew, E_add, E_smul, S.E_hNeg]; ring
    have hsym_W : E (fun z => gaussExpect (fun u => posPart (-W z - (m + τ * u)))) =
        E (fun z => gaussExpect (fun u => posPart (W z - (m + τ * u)))) := by
      rw [← E_comp_not (fun z => gaussExpect (fun u => posPart (-W z - (m + τ * u))))]
      congr 1; funext z
      have hWneg : W (fun i => !z i) = -W z := by
        dsimp [W]; unfold radSum
        have : ∑ j : ι, S.fibCoeffNeg j * sgn (!z j) = -(∑ j : ι, S.fibCoeffNeg j * sgn (z j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by cases z j <;> simp [sgn]
        rw [this, neg_div]
      rw [hWneg, neg_neg]
    have hsum_sym : E (fun z => symPosPartGauss m τ (W z)) =
        2 * E (fun z => gaussExpect (fun u => posPart (W z - (m + τ * u)))) := by
      have hpt_s : ∀ z, symPosPartGauss m τ (W z) =
          gaussExpect (fun u => posPart (W z - (m + τ * u))) +
          gaussExpect (fun u => posPart (-W z - (m + τ * u))) := fun z => by
        unfold symPosPartGauss gaussExpect
        have hrew : (fun u : ℝ => (posPart (W z - (m + τ * u)) + posPart (-W z - (m + τ * u))) * stdNormalPdf u) =
            fun u => posPart (W z - (m + τ * u)) * stdNormalPdf u +
              posPart (-W z - (m + τ * u)) * stdNormalPdf u := funext fun u => by ring
        rw [hrew, integral_add
          ((integrable_posPart_affine_mul_stdNormalPdf (W z - m) (-τ)).congr
            (Eventually.of_forall fun u => by dsimp only; congr 2; ring))
          ((integrable_posPart_affine_mul_stdNormalPdf (-W z - m) (-τ)).congr
            (Eventually.of_forall fun u => by dsimp only; congr 2; ring))]
      simp_rw [hpt_s, E_add, hsym_W]; ring
    linarith
  have hA := hone (μ - Δ)
  have hB := hone (μ + Δ)
  have hPhi : E (fun z => Phi2pt μ Δ τ (W z)) =
      (1 / 2 : ℝ) * E (fun z => symPosPartGauss (μ - Δ) τ (W z)) +
      (1 / 2 : ℝ) * E (fun z => symPosPartGauss (μ + Δ) τ (W z)) := by
    unfold Phi2pt; rw [E_add, E_smul, E_smul]
  linarith

/-- **`x̃_V` Variance-Shift Absorption (Section 4.3, eq. (2194)):**
With `x̃_V := W₁(d) + (v - V_-)` on a panel `x̃_V ≤ x_b` and `c_oth := 12 B_+² + 2 min(B_+², x_b)`:
- `v_+ = V_- + x̃_V + Δ`, `v_- = V_- + x̃_V - Δ`, and
- `S₄(F_+) + S₄(F_-) ≤ 2 B_+² V_- + c_oth * x̃_V`. -/
theorem xV_shift_absorption {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi V_lo x_b : ℝ}
    (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v) (hxb : S.W1d + (S.v - V_lo) ≤ x_b) :
    let txV := S.W1d + (S.v - V_lo)
    let c_oth := 12 * B_hi ^ 2 + 2 * min (B_hi ^ 2) x_b
    S.vPos = V_lo + txV + S.Delta ∧
    S.vNeg = V_lo + txV - S.Delta ∧
    pow_sum S.fibCoeffPos 4 + pow_sum S.fibCoeffNeg 4 ≤ 2 * B_hi ^ 2 * V_lo + c_oth * txV := by
  intro txV c_oth
  refine ⟨by unfold FourierSection.vPos; dsimp [txV]; ring,
    by unfold FourierSection.vNeg; dsimp [txV]; ring, ?_⟩
  rw [S.S4_fib_sum]
  have hB0 : 0 ≤ B_hi := S.β_nonneg.trans hBhi
  have ha_le : ∀ j : ι, S.a j ^ 2 ≤ B_hi ^ 2 := fun j =>
    pow_le_pow_left₀ (S.a_nonneg j) ((S.a_le_β j).trans hBhi) 2
  have hdh_le_a : ∀ j : ι, S.dh j ^ 2 ≤ B_hi ^ 2 := fun j => by
    rw [← sq_abs (S.dh j)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((S.hfib_mono j).trans ((S.a_le_β j).trans hBhi)) 2
  have hdh_le_W1 : ∀ j : ι, S.dh j ^ 2 ≤ S.W1d := fun j =>
    Finset.single_le_sum (f := fun i => S.dh i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hW1_le_xb : S.W1d ≤ x_b := by linarith
  have hS4c : 2 * S.S4c ≤ 2 * B_hi ^ 2 * S.v := by
    unfold FourierSection.S4c FourierSection.v pow_sum
    have h : ∑ j : ι, S.a j ^ 4 ≤ B_hi ^ 2 * ∑ j : ι, S.a j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        calc S.a j ^ 4 = S.a j ^ 2 * S.a j ^ 2 := by ring
          _ ≤ B_hi ^ 2 * S.a j ^ 2 := mul_le_mul_of_nonneg_right (ha_le j) (sq_nonneg _)
    linarith
  have hcross : 12 * ∑ j : ι, S.a j ^ 2 * S.dh j ^ 2 ≤ 12 * B_hi ^ 2 * S.W1d := by
    unfold FourierSection.W1d pow_sum
    have h : ∑ j : ι, S.a j ^ 2 * S.dh j ^ 2 ≤ B_hi ^ 2 * ∑ j : ι, S.dh j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha_le j) (sq_nonneg _)
    linarith
  have hdh4 : 2 * ∑ j : ι, S.dh j ^ 4 ≤ 2 * min (B_hi ^ 2) x_b * S.W1d := by
    unfold FourierSection.W1d pow_sum
    have h : ∑ j : ι, S.dh j ^ 4 ≤ min (B_hi ^ 2) x_b * ∑ j : ι, S.dh j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hmin : S.dh j ^ 2 ≤ min (B_hi ^ 2) x_b := le_min (hdh_le_a j) ((hdh_le_W1 j).trans hW1_le_xb)
      calc S.dh j ^ 4 = S.dh j ^ 2 * S.dh j ^ 2 := by ring
        _ ≤ min (B_hi ^ 2) x_b * S.dh j ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
    linarith
  have hmin_nn : 0 ≤ min (B_hi ^ 2) x_b := le_min (sq_nonneg B_hi) (by
    have hW1_nn : 0 ≤ S.W1d := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith)
  have hc_ge : 2 * B_hi ^ 2 ≤ c_oth := by dsimp [c_oth]; nlinarith [sq_nonneg B_hi]
  have hv_shift : 2 * B_hi ^ 2 * (S.v - V_lo) ≤ c_oth * (S.v - V_lo) :=
    mul_le_mul_of_nonneg_right hc_ge (sub_nonneg.mpr hVlo)
  dsimp [c_oth, txV] at *
  linarith

end YuQ9.Fourier


