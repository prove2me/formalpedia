-- Prove2me | Definitions.hex_98.hex_2e.Def_YuQ9_Fourier_Khintchine
-- name    : YuQ9_Fourier_Khintchine
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:22:39.327258+00:00
-- url     : https://prove2.me/theorems/982e10e8-342a-5ec1-9601-1eccf2eea329
-- title:
--   YuQ9.Fourier.Khintchine: clean re-lift of the upstream module, minimal header
-- statement:
--   Clean re-lift of the upstream module. The raw E-chain card for this module has a cumulative import closure that redeclares names the clean cards also declare, so it cannot sit in a closure next to them. This card carries the same declarations with a minimal header, so it can. The duplicate declaration is deliberate: the platform holds both, and no card imports both.

import Mathlib
import Definitions.hex_92.hex_57.Def_YuQ9_Fourier_BodyAux
import Definitions.hex_07.hex_86.Def_YuQ9_Fourier_GaussianAux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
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
# `YuQ9.Fourier.Khintchine`: 5-Line Gaussian-Smoothed Fourier–Khintchine Theorem and Coupled Rows

Formalizes Subsection 4.1 of `refs/yu_q9_end_to_end_proof.tex`:

1. **Theorem 4.1 (`fourier_khintchine_bound`, `fourier_khintchine_bound_support`)**:
   - Jensen Gaussian smoothing `E|W| ≤ E|W + s Z|` and exact Fourier representation
     `E|W + s Z| - a₀ σ = (2/π) ∫_{t>0} t⁻² e^{-s² t²/2} (e^{-t²/2} - ∏ cos(uᵢ t)) dt`.
   - Split at `T_cut = π / (2 δ)`, telescoping on `[0, T_cut]`, weighted AM–GM on `[T_cut, ∞)`,
     yielding `E|W| - a₀ ≤ a₀(σ - 1) + 2 I_exp(T_cut, σ²) + ∑ (I_body(uᵢ; s) + I_cos(uᵢ; s))`.
   - Polynomial body bound `I_body(u; s) / u⁴ ≤ M_body(u, s)` (via `body_poly_bound`).
   - Strict monotonicity `StrictMonoOn (fun u => I_cos u s / u ^ 4) (Set.Ioc 0 (u_mono s))`
     where `u_mono s = s π / √(1 + s²)`.
2. **Coupled Section Fourier–Khintchine Rows (Rows 98, 115–132)**:
   - Applying Theorem 4.1 to `F̃_±` with `w_± = β² + v + W₁(d) ± Δ`.
   - Exact spectral inequalities for `b = T_r d` uniformly on `r ∈ [0, r₀]`:
     - Row 98 (`E[b²]`),
     - Row 115 (`E[b² - r₀² d b]`),
     - Row 116 (`E[d b]`),
     - Row 117 (`E[Y⁴]` from `2 S₄(c)` lower bound),
     - Rows 118–132 (coupled `m_s W₁(d) - 2 S₄(c) ≤ B_s` substituted into Rows 115, 98, 116).
-/

namespace YuQ9.Fourier

open MeasureTheory Set Filter Finset QStab QStab.HC YuHalf.Cert
open scoped Topology

/-! ## 1. Definitions for Theorem 4.1 -/

/-- Body integral `I_body(u; s) = (2/π) ∫_0^{π/(2|u|)} e^{-(1+s²) t²/2} (1 - e^{u² t²/2} cos(u t)) / t² dt`. -/
noncomputable def I_body (u s : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * |u|)),
    Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
      ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2)

/-- Cosine tail integral `I_cos(u; s) = (2/π) u² ∫_{π/(2|u|)}^∞ e^{-s² t²/2} |cos(u t)|^{1/u²} / t² dt`. -/
noncomputable def I_cos (u s : ℝ) : ℝ :=
  (2 / Real.pi) * u ^ 2 * ∫ t in Ioi (Real.pi / (2 * |u|)),
    Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 2)

/-- Closed-form polynomial upper bound on `I_body(u; s) / u⁴` (Theorem 4.1, eq. (1546)). -/
noncomputable def M_body (u s : ℝ) : ℝ :=
  (a0 / (Real.sqrt (1 + s ^ 2)) ^ 3) *
    (1 / 12 + u ^ 2 / (15 * (1 + s ^ 2)) + (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s ^ 2) ^ 2)

/-- Monotonicity cutoff `u_mono(s) = s π / √(1 + s²)` for `|u| ↦ I_cos(u; s) / u⁴`. -/
noncomputable def u_mono (s : ℝ) : ℝ :=
  s * Real.pi / Real.sqrt (1 + s ^ 2)

/-- Additive smoothing + exponential-tail constant `A(δ, s) = a₀(σ - 1) + 2 I_exp(π/(2δ), σ²)`. -/
noncomputable def A_free (δ s : ℝ) : ℝ :=
  a0 * (Real.sqrt (1 + s ^ 2) - 1) + 2 * I_exp (Real.pi / (2 * δ)) (1 + s ^ 2)

/-- Combined per-coordinate kernel `g(u; s) = (I_body(u; s) + I_cos(u; s)) / u⁴`. -/
noncomputable def g_fk (u s : ℝ) : ℝ :=
  (I_body u s + I_cos u s) / u ^ 4

/-! ## 2. Gaussian Smoothing Jensen & Exact Fourier Representation -/

/-- Pointwise Jensen for symmetric Gaussian smoothing: `|w| ≤ E_Z[|w + s Z|]`. -/
theorem abs_le_gaussExpect_add (w s : ℝ) :
    |w| ≤ gaussExpect (fun z => |w + s * z|) := by
  have hsym : gaussExpect (fun z => |w - s * z|) = gaussExpect (fun z => |w + s * z|) := by
    unfold gaussExpect
    have hcomp := Measure.integral_comp_mul_left (fun z : ℝ => |w + s * z| * stdNormalPdf z) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    rw [← hcomp]
    congr 1; funext z
    rw [show (-1 : ℝ) * z = -z by ring, stdNormalPdf_neg]; congr 2; ring
  have hint_abs : ∀ a b : ℝ, Integrable (fun z : ℝ => |a + b * z| * stdNormalPdf z) := fun a b => by
    have hdom : Integrable (fun z : ℝ => (|a| + |b| * (1 + z ^ 2)) * stdNormalPdf z) := by
      have h0 := integrable_stdNormalPdf.const_mul (|a| + |b|)
      have h2 := (integrable_pow_mul_stdNormalPdf 2).const_mul |b|
      exact (h0.add h2).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (stdNormalPdf_pos z)]
    have h1 : |a + b * z| ≤ |a| + |b| * |z| := (abs_add_le a (b * z)).trans (by rw [abs_mul])
    have hz : |z| ≤ 1 + z ^ 2 := by
      rcases le_or_gt |z| 1 with h | h
      · linarith [sq_nonneg z]
      · rw [← sq_abs]; nlinarith [abs_nonneg z]
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg b]) (stdNormalPdf_nonneg z)
  have havg : gaussExpect (fun z => |w + s * z|) =
      gaussExpect (fun z => (|w + s * z| + |w - s * z|) / 2) := by
    unfold gaussExpect
    have hrew : (fun z : ℝ => (|w + s * z| + |w - s * z|) / 2 * stdNormalPdf z) =
        fun z => (1 / 2 : ℝ) * (|w + s * z| * stdNormalPdf z) +
          (1 / 2 : ℝ) * (|w - s * z| * stdNormalPdf z) := funext fun z => by ring
    rw [hrew, integral_add ((hint_abs w s).const_mul _)
      (by simpa [sub_eq_add_neg, neg_mul] using (hint_abs w (-s)).const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul]
    have hs' : ∫ z : ℝ, |w - s * z| * stdNormalPdf z = ∫ z : ℝ, |w + s * z| * stdNormalPdf z := hsym
    rw [hs']; ring
  rw [havg, ← gaussExpect_const |w|]
  unfold gaussExpect
  refine integral_mono (integrable_stdNormalPdf.const_mul _) ?_ fun z => ?_
  · have hrew : (fun z : ℝ => (|w + s * z| + |w - s * z|) / 2 * stdNormalPdf z) =
        fun z => (1 / 2 : ℝ) * (|w + s * z| * stdNormalPdf z) +
          (1 / 2 : ℝ) * (|w - s * z| * stdNormalPdf z) := funext fun z => by ring
    rw [hrew]
    exact ((hint_abs w s).const_mul _).add
      (by simpa [sub_eq_add_neg, neg_mul] using (hint_abs w (-s)).const_mul (1 / 2 : ℝ))
  · refine mul_le_mul_of_nonneg_right ?_ (stdNormalPdf_nonneg z)
    have htri : |2 * w| ≤ |w + s * z| + |w - s * z| := by
      have : 2 * w = (w + s * z) + (w - s * z) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith

/-- Exact Gaussian-smoothed Fourier representation for a Rademacher sum `W = radSum u` (`s > 0`):
`E[E_Z[|W + s Z|]] - a₀ √(1 + s²) = (2/π) ∫_{t>0} (e^{-s² t²/2} / t²) (e^{-t²/2} - ∏ cos(uᵢ t)) dt`. -/
theorem E_abs_radSum_gauss_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    E (fun x => gaussExpect (fun z => |radSum u x + s * z|)) - a0 * Real.sqrt (1 + s ^ 2) =
      (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t)) := by
  have h := E_symPosPartGauss_sub_gauss u 0 hs
  have hsig : symPosPartGauss 0 (Real.sqrt (1 + s ^ 2)) 0 = a0 * Real.sqrt (1 + s ^ 2) := by
    rw [symPosPartGauss_at_zero 0 (Real.sqrt_pos.mpr (by positivity)), zero_div, zero_mul, sub_zero,
      a0_eq_two_mul_stdNormalPdf_zero]
    ring
  rw [hsig] at h
  simp_rw [symPosPartGauss_zero_m] at h
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp

/-! ## 3. Integrability and Bounds for `I_body` and `I_cos` -/

lemma I_body_even (u s : ℝ) : I_body (-u) s = I_body u s := by
  unfold I_body
  simp only [abs_neg, neg_sq, neg_mul, Real.cos_neg]

lemma I_cos_even (u s : ℝ) : I_cos (-u) s = I_cos u s := by
  unfold I_cos
  simp only [abs_neg, neg_sq, neg_mul, Real.cos_neg]

lemma integrableOn_I_body_integrand {u s : ℝ} (hu : u ≠ 0) (_hs : 0 < s) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
        ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2))
      (Ioc 0 (Real.pi / (2 * |u|))) volume := by
  have hT : 0 < Real.pi / (2 * |u|) := div_pos Real.pi_pos (by positivity)
  have hdom : IntegrableOn (fun t : ℝ =>
      Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
        (u ^ 4 * t ^ 2 / 12 + u ^ 6 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 8 * t ^ 6))
      (Ioc 0 (Real.pi / (2 * |u|))) volume :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / (2 * |u|))).1
  have hmeas : AEStronglyMeasurable (fun t : ℝ =>
      Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
        ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2))
      (volume.restrict (Ioc 0 (Real.pi / (2 * |u|)))) := by
    have hcont : ContinuousOn (fun t : ℝ =>
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2))
        (Ioc 0 (Real.pi / (2 * |u|))) := by
      refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
      exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop)) (fun t ht => (sq_pos_of_pos ht.1).ne')
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have hut : |u * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos ht.1]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2
    linarith
  have hcos := cos_le_exp_neg_sq_div_two hut
  have hnn_num : 0 ≤ 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) := by
    have hmul := mul_le_mul_of_nonneg_left hcos.2 (Real.exp_pos (u ^ 2 * t ^ 2 / 2)).le
    rw [← Real.exp_add, show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring, Real.exp_zero] at hmul
    linarith
  have hpoly := body_poly_bound hut
  have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hnn_num hsq_pos.le))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [div_le_iff₀ hsq_pos]
  have hpoly' : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
      (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 := by
    simpa [mul_pow] using hpoly
  linarith [show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
    (u ^ 4 * t ^ 2 / 12 + u ^ 6 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 8 * t ^ 6) * t ^ 2 by ring]

lemma integrableOn_I_cos_integrand {u s T : ℝ} (hu : u ≠ 0) (hs : 0 < s) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 2))
      (Ioi T) volume := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) (Ioi T) volume :=
    integrableOn_exp_div_sq hT (sq_pos_of_pos hs)
  have hmeas : AEStronglyMeasurable (fun t : ℝ =>
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 2))
      (volume.restrict (Ioi T)) := by
    have h1 : Continuous (fun t : ℝ => |Real.cos (u * t)| ^ (1 / u ^ 2)) := by
      refine Continuous.rpow_const (by fun_prop) fun t => Or.inr (by positivity)
    have hcont : ContinuousOn (fun t : ℝ =>
        Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 2)) (Ioi T) :=
      ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
        (ContinuousOn.div h1.continuousOn (Continuous.continuousOn (by fun_prop))
          (fun t ht => (sq_pos_of_pos (hT.trans ht)).ne'))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hexp.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := hT.trans ht
  have hrp_nn : 0 ≤ |Real.cos (u * t)| ^ (1 / u ^ 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hrp_le : |Real.cos (u * t)| ^ (1 / u ^ 2) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hrp_nn (sq_nonneg t)))]
  calc Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 2)
      ≤ Real.exp (-(s ^ 2 * t ^ 2) / 2) * (1 / t ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp_le (sq_nonneg t)) (Real.exp_pos _).le
    _ = Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2 := by ring

lemma I_body_nonneg {u s : ℝ} (hu : u ≠ 0) : 0 ≤ I_body u s := by
  unfold I_body
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun t ht => ?_)
  have hut : |u * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos ht.1]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2
    linarith
  have hcos := (cos_le_exp_neg_sq_div_two hut).2
  have hnn : 0 ≤ 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) := by
    have hmul := mul_le_mul_of_nonneg_left hcos (Real.exp_pos (u ^ 2 * t ^ 2 / 2)).le
    rw [← Real.exp_add, show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring, Real.exp_zero] at hmul
    linarith
  exact mul_nonneg (Real.exp_pos _).le (div_nonneg hnn (sq_nonneg t))

lemma I_cos_nonneg (u s : ℝ) : 0 ≤ I_cos u s := by
  unfold I_cos
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => ?_)
  exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg t))

/-! ## 4. Theorem 4.1: The 5-Line Gaussian-Smoothed Fourier–Khintchine Theorem -/

/-- **Theorem 4.1 (5-Line Gaussian-Smoothed Fourier–Khintchine Bound):**
for a normalized Rademacher sum `W = ∑ uᵢ Xᵢ` with nonzero `uᵢ`, `∑ uᵢ² = 1`, `max |uᵢ| ≤ δ`,
`δ > 0`, and any smoothing `s > 0`, letting `σ = √(1 + s²)` and `T_cut = π / (2 δ)`:
`E|W| - a₀ ≤ a₀(σ - 1) + 2 I_exp(T_cut, σ²) + ∑ᵢ (I_body(uᵢ; s) + I_cos(uᵢ; s))`. -/
theorem fourier_khintchine_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hnorm : ∑ i : ι, u i ^ 2 = 1) (hne : ∀ i, u i ≠ 0) (hcap : ∀ i, |u i| ≤ δ) :
    E (fun x => |radSum u x|) - a0 ≤
      a0 * (Real.sqrt (1 + s ^ 2) - 1) + 2 * I_exp (Real.pi / (2 * δ)) (1 + s ^ 2) +
        ∑ i : ι, (I_body (u i) s + I_cos (u i) s) := by
  have hjensen : E (fun x => |radSum u x|) ≤
      E (fun x => gaussExpect (fun z => |radSum u x + s * z|)) :=
    E_mono fun x => abs_le_gaussExpect_add (radSum u x) s
  have hf := E_abs_radSum_gauss_sub_eq u hs
  set T : ℝ := Real.pi / (2 * δ)
  have hT : 0 < T := div_pos Real.pi_pos (by positivity)
  set F : ℝ → ℝ := fun t =>
    (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) * (Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t))
  -- `F` is integrable on `Ioi 0`:
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_one_sub_cos_div_sq_mul_exp 0 hs
    have hprod : IntegrableOn (fun t : ℝ =>
        (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (0 * t) *
          Real.exp (-(s ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι) (Ioi (0 : ℝ)) volume :=
      (integrable_finsetSum Finset.univ fun x _ => h1 (radSum u x)).div_const _
    have hprod' : IntegrableOn (fun t : ℝ =>
        ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2))
        (Ioi (0 : ℝ)) volume := by
      refine hprod.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      have hpull : (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) *
          Real.cos (0 * t) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι =
          E (fun x => 1 - Real.cos (t * radSum u x)) / t ^ 2 * Real.exp (-(s ^ 2 * t ^ 2) / 2) := by
        unfold E; simp only [zero_mul, Real.cos_zero, mul_one]
        rw [← Finset.sum_mul, ← Finset.sum_div]; ring
      rw [hpull]
      have hrew : (fun x : ι → Bool => 1 - Real.cos (t * radSum u x)) =
          fun x => (1 : ℝ) + (-1 : ℝ) * Real.cos (t * radSum u x) := funext fun x => by ring
      rw [hrew, E_add, E_const, E_smul, E_cos_radSum]
      have hcomm : ∏ i, Real.cos (t * u i) = ∏ i, Real.cos (u i * t) :=
        Finset.prod_congr rfl fun i _ => by rw [mul_comm]
      rw [hcomm]; ring
    have hexp : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2))
        (Ioi (0 : ℝ)) volume := by
      have hb : 0 < s ^ 2 / 2 := by positivity
      have hd : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(s ^ 2 * t ^ 2) / 2))
          (Ioi (0 : ℝ)) volume :=
        (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by ring_nf)).const_mul
          (1 / 2)).integrableOn
      refine hd.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
        have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
      have h1 : |1 - Real.exp (-(t ^ 2) / 2)| / t ^ 2 ≤ 1 / 2 := by
        rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos ht)]; linarith
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    exact (hprod'.sub hexp).congr_fun (fun t _ => by dsimp [F]; ring) measurableSet_Ioi
  -- Split `Ioi 0 = Ioc 0 T ∪ Ioi T`:
  have hsplit_int : ∫ t in Ioi (0 : ℝ), F t = (∫ t in Ioc 0 T, F t) + (∫ t in Ioi T, F t) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi hT.le))]
  -- Part A: Body `[0, T]` via telescoping:
  have hbody : (2 / Real.pi) * ∫ t in Ioc 0 T, F t ≤ ∑ i : ι, I_body (u i) s := by
    have hT_le : ∀ i : ι, T ≤ Real.pi / (2 * |u i|) := fun i => by
      have hpos_i : 0 < |u i| := abs_pos.mpr (hne i)
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hcap i])
    have hint_rhs : ∀ i : ι, IntegrableOn (fun t : ℝ =>
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2))
        (Ioc 0 T) volume := fun i =>
      (integrableOn_I_body_integrand (hne i) hs).mono_set (Ioc_subset_Ioc_right (hT_le i))
    have hpt : ∀ t ∈ Ioc (0 : ℝ) T, F t ≤ ∑ i : ι,
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) := by
      intro t ht
      have hp_mem : ∀ i ∈ (Finset.univ : Finset ι),
          0 ≤ Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) ∧
          Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) ≤ 1 := by
        intro i _
        have hut : |u i * t| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos ht.1]
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp ht.2
          have h2 : |u i| * t ≤ δ * t := mul_le_mul_of_nonneg_right (hcap i) ht.1.le
          linarith
        have hcos := cos_le_exp_neg_sq_div_two hut
        refine ⟨mul_nonneg (Real.exp_pos _).le hcos.1, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hcos.2 (Real.exp_pos (u i ^ 2 * t ^ 2 / 2)).le
        rw [← Real.exp_add, show u i ^ 2 * t ^ 2 / 2 + -((u i * t) ^ 2) / 2 = 0 by ring,
          Real.exp_zero] at hmul
        exact hmul
      have htele := (one_sub_prod_le_sum Finset.univ
        (fun i => Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t))
        (fun i hi => (hp_mem i hi).1) (fun i hi => (hp_mem i hi).2)).2
      have hprod_exp : Real.exp (-(t ^ 2) / 2) *
          ∏ i : ι, (Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) =
          ∏ i : ι, Real.cos (u i * t) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add]
        have hsum_u : ∑ i : ι, u i ^ 2 * t ^ 2 / 2 = t ^ 2 / 2 := by
          have : ∑ i : ι, u i ^ 2 * t ^ 2 / 2 = (∑ i : ι, u i ^ 2) * (t ^ 2 / 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hnorm, one_mul]
        rw [hsum_u, show -(t ^ 2) / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]
      have hdiff_le : Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t) ≤
          Real.exp (-(t ^ 2) / 2) * ∑ i : ι, (1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) := by
        have heq : Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t) =
            Real.exp (-(t ^ 2) / 2) * (1 - ∏ i, (Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t))) := by
          rw [mul_sub, mul_one, hprod_exp]
        rw [heq]
        exact mul_le_mul_of_nonneg_left htele (Real.exp_pos _).le
      have hcomb := mul_le_mul_of_nonneg_left hdiff_le
        (div_nonneg (Real.exp_pos (-(s ^ 2 * t ^ 2) / 2)).le (sq_nonneg t))
      dsimp only [F]
      refine hcomb.trans_eq ?_
      rw [← mul_assoc, mul_comm (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2), mul_div_assoc',
        ← Real.exp_add, show -(t ^ 2) / 2 + -(s ^ 2 * t ^ 2) / 2 = -((1 + s ^ 2) * t ^ 2) / 2 by ring,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hint_mono := setIntegral_mono_on (hF_int.mono_set Ioc_subset_Ioi_self)
      (integrable_finsetSum Finset.univ fun i _ => hint_rhs i) measurableSet_Ioc hpt
    rw [integral_finsetSum Finset.univ fun i _ => hint_rhs i] at hint_mono
    calc (2 / Real.pi) * ∫ t in Ioc 0 T, F t
        ≤ (2 / Real.pi) * ∑ i : ι, ∫ t in Ioc 0 T,
            Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = ∑ i : ι, (2 / Real.pi) * ∫ t in Ioc 0 T,
            Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : ι, I_body (u i) s := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold I_body
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_set (integrableOn_I_body_integrand (hne i) hs)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
            (Eventually.of_forall (Ioc_subset_Ioc_right (hT_le i)))
          have hut : |u i * t| ≤ Real.pi / 2 := by
            have hpos_i : 0 < |u i| := abs_pos.mpr (hne i)
            rw [abs_mul, abs_of_pos ht.1]
            have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u i|)).mp ht.2
            linarith
          have hcos := (cos_le_exp_neg_sq_div_two hut).2
          have hnn : 0 ≤ 1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) := by
            have hmul := mul_le_mul_of_nonneg_left hcos (Real.exp_pos (u i ^ 2 * t ^ 2 / 2)).le
            rw [← Real.exp_add, show u i ^ 2 * t ^ 2 / 2 + -((u i * t) ^ 2) / 2 = 0 by ring,
              Real.exp_zero] at hmul
            linarith
          exact mul_nonneg (Real.exp_pos _).le (div_nonneg hnn (sq_nonneg t))
  -- Part B: Tail `[T, ∞)` via weighted AM–GM:
  have htail : (2 / Real.pi) * ∫ t in Ioi T, F t ≤
      2 * I_exp T (1 + s ^ 2) + ∑ i : ι, I_cos (u i) s := by
    have hpt : ∀ t ∈ Ioi T, F t ≤
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 +
          ∑ i : ι, u i ^ 2 * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2)) := by
      intro t ht
      have hamgm : |∏ i : ι, Real.cos (u i * t)| ≤
          ∑ i : ι, u i ^ 2 * |Real.cos (u i * t)| ^ (1 / u i ^ 2) := by
        have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
          (fun i => u i ^ 2) (fun i => |Real.cos (u i * t)| ^ (1 / u i ^ 2))
          (fun i _ => sq_nonneg _) hnorm (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
        have hprod_eq : ∏ i : ι, (|Real.cos (u i * t)| ^ (1 / u i ^ 2)) ^ (u i ^ 2) =
            |∏ i : ι, Real.cos (u i * t)| := by
          rw [Finset.abs_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (sq_pos_of_ne_zero (hne i)).ne',
            Real.rpow_one]
        rwa [hprod_eq] at hgm
      have hneg_prod : -∏ i : ι, Real.cos (u i * t) ≤
          ∑ i : ι, u i ^ 2 * |Real.cos (u i * t)| ^ (1 / u i ^ 2) :=
        (neg_le_abs _).trans hamgm
      have hdiff : Real.exp (-(t ^ 2) / 2) - ∏ i : ι, Real.cos (u i * t) ≤
          Real.exp (-(t ^ 2) / 2) + ∑ i : ι, u i ^ 2 * |Real.cos (u i * t)| ^ (1 / u i ^ 2) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff
        (div_nonneg (Real.exp_pos (-(s ^ 2 * t ^ 2) / 2)).le (sq_nonneg t))
      dsimp only [F]
      refine hmul.trans_eq ?_
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2)
        (Ioi T) volume := integrableOn_exp_div_sq hT (by positivity)
    have hint2 : ∀ i : ι, IntegrableOn (fun t : ℝ =>
        u i ^ 2 * (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2)))
        (Ioi T) volume := fun i =>
      (integrableOn_I_cos_integrand (hne i) hs hT).const_mul (u i ^ 2)
    have hsum_int : IntegrableOn (fun t : ℝ =>
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 +
          ∑ i : ι, u i ^ 2 * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2))) (Ioi T) volume :=
      (hint1.add (integrable_finsetSum Finset.univ fun i _ => hint2 i)).congr_fun
        (fun _ _ => rfl) measurableSet_Ioi
    have hint_mono := setIntegral_mono_on (hF_int.mono_set (Ioi_subset_Ioi hT.le))
      hsum_int measurableSet_Ioi hpt
    rw [integral_add hint1 (integrable_finsetSum Finset.univ fun i _ => hint2 i),
      integral_finsetSum Finset.univ fun i _ => hint2 i] at hint_mono
    have hsplit_i : ∀ i : ι,
        (2 / Real.pi) * (∫ t in Ioi T, u i ^ 2 * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
          (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2))) ≤
        u i ^ 2 * I_exp T (1 + s ^ 2) + I_cos (u i) s := by
      intro i
      set Ti : ℝ := Real.pi / (2 * |u i|)
      have hpos_i : 0 < |u i| := abs_pos.mpr (hne i)
      have hT_le_Ti : T ≤ Ti :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hcap i])
      have hint_i := integrableOn_I_cos_integrand (hne i) hs hT
      rw [integral_const_mul]
      have hunion : Ioi T = Ioc T Ti ∪ Ioi Ti := (Ioc_union_Ioi_eq_Ioi hT_le_Ti).symm
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_i.mono_set Ioc_subset_Ioi_self) (hint_i.mono_set (Ioi_subset_Ioi hT_le_Ti))]
      have hpiece1 : ∫ t in Ioc T Ti,
          Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2) ≤
          ∫ t in Ioi T, Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
        calc ∫ t in Ioc T Ti,
              Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2)
            ≤ ∫ t in Ioc T Ti, Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
              refine setIntegral_mono_on (hint_i.mono_set Ioc_subset_Ioi_self)
                (hint1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
              have ht0 : 0 < t := hT.trans ht.1
              have hut : |u i * t| ≤ Real.pi / 2 := by
                rw [abs_mul, abs_of_pos ht0]
                have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u i|)).mp ht.2
                linarith
              have hcos := cos_le_exp_neg_sq_div_two hut
              have hrp : |Real.cos (u i * t)| ^ (1 / u i ^ 2) ≤ Real.exp (-(t ^ 2) / 2) := by
                rw [abs_of_nonneg hcos.1]
                calc Real.cos (u i * t) ^ (1 / u i ^ 2)
                    ≤ (Real.exp (-((u i * t) ^ 2) / 2)) ^ (1 / u i ^ 2) :=
                      Real.rpow_le_rpow hcos.1 hcos.2 (by positivity)
                  _ = Real.exp (-(t ^ 2) / 2) := by
                      rw [← Real.exp_mul]
                      congr 1; field_simp [(hne i)]
              calc Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2)
                  ≤ Real.exp (-(s ^ 2 * t ^ 2) / 2) * (Real.exp (-(t ^ 2) / 2) / t ^ 2) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp (sq_nonneg t)) (Real.exp_pos _).le
                _ = Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
                    rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
          _ ≤ ∫ t in Ioi T, Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 :=
              setIntegral_mono_set hint1
                (ae_of_all _ fun t => div_nonneg (Real.exp_pos _).le (sq_nonneg t))
                (Eventually.of_forall Ioc_subset_Ioi_self)
      have hmul_p := mul_le_mul_of_nonneg_left hpiece1
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi) (sq_nonneg (u i)))
      unfold I_exp I_cos
      linarith [show (2 / Real.pi) * (u i ^ 2 * ((∫ t in Ioc T Ti,
          Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2)) +
          ∫ t in Ioi Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2))) =
        (2 / Real.pi) * u i ^ 2 * (∫ t in Ioc T Ti,
          Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2)) +
        (2 / Real.pi) * u i ^ 2 * (∫ t in Ioi Ti,
          Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2)) by ring]
    have hsum_i : ∑ i : ι, (2 / Real.pi) * (∫ t in Ioi T, u i ^ 2 *
        (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2))) ≤
        I_exp T (1 + s ^ 2) + ∑ i : ι, I_cos (u i) s := by
      calc ∑ i : ι, (2 / Real.pi) * (∫ t in Ioi T, u i ^ 2 *
              (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2)))
          ≤ ∑ i : ι, (u i ^ 2 * I_exp T (1 + s ^ 2) + I_cos (u i) s) :=
            Finset.sum_le_sum fun i _ => hsplit_i i
        _ = (∑ i : ι, u i ^ 2) * I_exp T (1 + s ^ 2) + ∑ i : ι, I_cos (u i) s := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = I_exp T (1 + s ^ 2) + ∑ i : ι, I_cos (u i) s := by rw [hnorm, one_mul]
    calc (2 / Real.pi) * ∫ t in Ioi T, F t
        ≤ (2 / Real.pi) * ((∫ t in Ioi T, Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2) +
            ∑ i : ι, ∫ t in Ioi T, u i ^ 2 * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
              (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2))) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = I_exp T (1 + s ^ 2) + ∑ i : ι, (2 / Real.pi) * (∫ t in Ioi T, u i ^ 2 *
            (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (1 / u i ^ 2) / t ^ 2))) := by
          unfold I_exp; rw [mul_add, Finset.mul_sum]
      _ ≤ 2 * I_exp T (1 + s ^ 2) + ∑ i : ι, I_cos (u i) s := by linarith
  have hsum_comb : ∑ i : ι, (I_body (u i) s + I_cos (u i) s) =
      (∑ i : ι, I_body (u i) s) + ∑ i : ι, I_cos (u i) s := Finset.sum_add_distrib
  rw [hsplit_int, mul_add] at hf
  linarith

/-- Support-restricted version of Theorem 4.1 allowing zero coordinates `u i = 0`. -/
theorem fourier_khintchine_bound_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hnorm : ∑ i : ι, u i ^ 2 = 1) (hcap : ∀ i, |u i| ≤ δ) :
    E (fun x => |radSum u x|) - a0 ≤
      a0 * (Real.sqrt (1 + s ^ 2) - 1) + 2 * I_exp (Real.pi / (2 * δ)) (1 + s ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (I_body (u i) s + I_cos (u i) s) := by
  let supp : Finset ι := Finset.univ.filter (fun i => u i ≠ 0)
  let uS : supp → ℝ := fun i => u i.1
  have hnormS : ∑ i : supp, uS i ^ 2 = 1 := by
    rw [← hnorm]
    have h1 : ∑ i : supp, uS i ^ 2 = ∑ i ∈ supp, u i ^ 2 := Finset.sum_coe_sort supp (fun i => u i ^ 2)
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi => ?_
    have : u i = 0 := by simpa [supp] using hi
    simp [this]
  have hneS : ∀ i : supp, uS i ≠ 0 := fun i => (Finset.mem_filter.mp i.2).2
  have hcapS : ∀ i : supp, |uS i| ≤ δ := fun i => hcap i.1
  have hmain := fourier_khintchine_bound uS hδ hs hnormS hneS hcapS
  -- Show `E |radSum u| = E |radSum uS|` (dropping zero coordinates preserves distribution!):
  have hEeq : E (fun x : ι → Bool => |radSum u x|) = E (fun y : supp → Bool => |radSum uS y|) := by
    let e : ι ≃ supp ⊕ {i : ι // i ∉ supp} :=
      (Equiv.sumCompl (fun i : ι => i ∈ supp)).symm
    have hrad : ∀ x : ι → Bool, radSum u x = radSum uS (fun i => x i.1) := fun x => by
      unfold radSum
      have hsub : ∑ i : ι, u i * sgn (x i) = ∑ i ∈ supp, u i * sgn (x i) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi => ?_
        have : u i = 0 := by simpa [supp] using hi
        simp [this]
      rw [hsub, ← Finset.sum_coe_sort supp (fun i => u i * sgn (x i))]
    have hsum_eq : ∑ x : ι → Bool, |radSum u x| =
        2 ^ Fintype.card {i : ι // i ∉ supp} * ∑ y : supp → Bool, |radSum uS y| := by
      let φ : (ι → Bool) ≃ (supp → Bool) × ({i : ι // i ∉ supp} → Bool) :=
        (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
      have hbij := Fintype.sum_equiv φ (fun x => |radSum u x|)
        (fun p => |radSum uS p.1|) fun x => by
          rw [hrad x]; congr 2
      rw [hbij, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hcard : Fintype.card ι = Fintype.card supp + Fintype.card {i : ι // i ∉ supp} := by
      have := Fintype.card_congr e
      rwa [Fintype.card_sum] at this
    unfold E
    rw [hsum_eq, hcard, pow_add]
    have h2 : (2 : ℝ) ^ Fintype.card {i : ι // i ∉ supp} ≠ 0 := by positivity
    field_simp [h2]
  rw [hEeq]
  have hsumS : ∑ i : supp, (I_body (uS i) s + I_cos (uS i) s) =
      ∑ i ∈ supp, (I_body (u i) s + I_cos (u i) s) :=
    Finset.sum_coe_sort supp (fun i => I_body (u i) s + I_cos (u i) s)
  rwa [hsumS] at hmain

/-! ## 5. Polynomial Body Bound `I_body(u; s) / u⁴ ≤ M_body(u, s)` -/

/-- **Theorem 4.1 Polynomial Body Bound (eq. (1546)):**
for any `u ≠ 0` and `s > 0`, `I_body(u; s) / u⁴ ≤ M_body(u, s)`. -/
theorem I_body_div_pow_four_le {u s : ℝ} (hu : u ≠ 0) (hs : 0 < s) :
    I_body u s / u ^ 4 ≤ M_body u s := by
  have hu4 : 0 < u ^ 4 := by positivity
  set α : ℝ := 1 + s ^ 2
  have hα : 0 < α := by positivity
  set σ : ℝ := Real.sqrt α
  have hσ : 0 < σ := Real.sqrt_pos.mpr hα
  have hσ2 : σ ^ 2 = α := Real.sq_sqrt hα.le
  have hT : 0 < Real.pi / (2 * |u|) := div_pos Real.pi_pos (by positivity)
  have hdom_int : IntegrableOn (fun t : ℝ =>
      Real.exp (-(α * t ^ 2) / 2) *
        (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6))
      (Ioi (0 : ℝ)) volume := by
    have heq_exp : ∀ t : ℝ, -(α / 2) * t ^ 2 = -(α * t ^ 2) / 2 := fun t => by ring
    have h2 : Integrable (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2))) :=
      ((integrable_pow_mul_exp_neg_mul_sq 2 (b := α / 2) (by positivity)).congr
        (Eventually.of_forall fun t => by dsimp only; rw [heq_exp])).const_mul (1 / 12 : ℝ)
    have h4 : Integrable (fun t : ℝ => (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2))) :=
      ((integrable_pow_mul_exp_neg_mul_sq 4 (b := α / 2) (by positivity)).congr
        (Eventually.of_forall fun t => by dsimp only; rw [heq_exp])).const_mul (u ^ 2 / 45)
    have h6 : Integrable (fun t : ℝ => ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(α * t ^ 2) / 2))) :=
      ((integrable_pow_mul_exp_neg_mul_sq 6 (b := α / 2) (by positivity)).congr
        (Eventually.of_forall fun t => by dsimp only; rw [heq_exp])).const_mul ((43 / 10000 : ℝ) * u ^ 4)
    exact ((h2.add h4).add h6).integrableOn.congr_fun
      (fun t _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hstep1 : I_body u s / u ^ 4 ≤
      (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(α * t ^ 2) / 2) *
          (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) := by
    unfold I_body
    rw [mul_div_assoc, ← integral_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∫ t in Ioc 0 (Real.pi / (2 * |u|)),
          Real.exp (-(α * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4
        ≤ ∫ t in Ioc 0 (Real.pi / (2 * |u|)),
            Real.exp (-(α * t ^ 2) / 2) *
              (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) := by
          refine setIntegral_mono_on ((integrableOn_I_body_integrand hu hs).div_const _)
            (hdom_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
          have hut : |u * t| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_of_pos ht.1]
            have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2
            linarith
          have hpoly := body_poly_bound hut
          have hpoly' : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4 ≤
              t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6 := by
            rw [div_le_iff₀ hu4, div_le_iff₀ (sq_pos_of_pos ht.1)]
            have hp : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
                (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 := by
              simpa [mul_pow] using hpoly
            linarith [show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
              (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * u ^ 4 * t ^ 2 by ring]
          calc Real.exp (-(α * t ^ 2) / 2) *
                ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4
              = Real.exp (-(α * t ^ 2) / 2) *
                  ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4) := by ring
            _ ≤ Real.exp (-(α * t ^ 2) / 2) *
                  (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) :=
                mul_le_mul_of_nonneg_left hpoly' (Real.exp_pos _).le
      _ ≤ ∫ t in Ioi (0 : ℝ),
            Real.exp (-(α * t ^ 2) / 2) *
              (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) :=
          setIntegral_mono_set hdom_int
            (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (by positivity))
            (Eventually.of_forall Ioc_subset_Ioi_self)
  refine hstep1.trans_eq ?_
  have hsp : (fun t : ℝ => Real.exp (-(α * t ^ 2) / 2) *
      (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6)) =
      fun t => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
        (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2)) +
        ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(α * t ^ 2) / 2)) :=
    funext fun t => by ring
  have hi2 : IntegrableOn (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)))
      (Ioi (0 : ℝ)) volume :=
    (((integrable_pow_mul_exp_neg_mul_sq 2 (b := α / 2) (by positivity)).congr
      (Eventually.of_forall fun t => by dsimp only; rw [show -(α / 2) * t ^ 2 = -(α * t ^ 2) / 2 by ring])).const_mul _).integrableOn
  have hi4 : IntegrableOn (fun t : ℝ => (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2)))
      (Ioi (0 : ℝ)) volume :=
    (((integrable_pow_mul_exp_neg_mul_sq 4 (b := α / 2) (by positivity)).congr
      (Eventually.of_forall fun t => by dsimp only; rw [show -(α / 2) * t ^ 2 = -(α * t ^ 2) / 2 by ring])).const_mul _).integrableOn
  have hi6 : IntegrableOn (fun t : ℝ => ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(α * t ^ 2) / 2)))
      (Ioi (0 : ℝ)) volume :=
    (((integrable_pow_mul_exp_neg_mul_sq 6 (b := α / 2) (by positivity)).congr
      (Eventually.of_forall fun t => by dsimp only; rw [show -(α / 2) * t ^ 2 = -(α * t ^ 2) / 2 by ring])).const_mul _).integrableOn
  have hi24 : IntegrableOn (fun t : ℝ =>
      (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
      (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2))) (Ioi (0 : ℝ)) volume :=
    (hi2.add hi4).congr_fun (fun _ _ => rfl) measurableSet_Ioi
  rw [hsp, integral_add hi24 hi6, integral_add hi2 hi4,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_sq_mul_exp_neg_sq hα, integral_Ioi_pow4_mul_exp_neg_sq hα,
    integral_Ioi_pow6_mul_exp_neg_sq hα]
  unfold M_body a0
  have hcoef : (2 / Real.pi) * (Real.sqrt (Real.pi / (2 * α)) / α) =
      Real.sqrt (2 / Real.pi) / σ ^ 3 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hrew1 : Real.sqrt (Real.pi / (2 * α)) = Real.sqrt Real.pi / (Real.sqrt 2 * σ) := by
      rw [Real.sqrt_div hpi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hrew2 : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) Real.pi
    rw [hrew1, hrew2, ← hσ2]
    field_simp [hpi.ne', hspi, hs2, hσ.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hpi.le]; ring
  calc (2 / Real.pi) *
        (1 / 12 * (Real.sqrt (Real.pi / (2 * α)) / α) +
         u ^ 2 / 45 * (3 * Real.sqrt (Real.pi / (2 * α)) / α ^ 2) +
         43 / 10000 * u ^ 4 * (15 * Real.sqrt (Real.pi / (2 * α)) / α ^ 3))
      = ((2 / Real.pi) * (Real.sqrt (Real.pi / (2 * α)) / α)) *
          (1 / 12 + u ^ 2 / (15 * α) + (15 * 43 / 10000 : ℝ) * u ^ 4 / α ^ 2) := by
        field_simp [hα.ne']; ring
    _ = Real.sqrt (2 / Real.pi) / σ ^ 3 *
          (1 / 12 + u ^ 2 / (15 * α) + (15 * 43 / 10000 : ℝ) * u ^ 4 / α ^ 2) := by
        rw [hcoef]

/-! ## 6. Strict Monotonicity of `u ↦ I_cos(u; s) / u⁴` on `(0, u_mono(s)]` -/

/-- Substitution `τ = u t` for `u > 0`:
`I_cos(u; s) / u⁴ = (2/π) ∫_{τ > π/2} τ⁻² u⁻¹ exp(-s² τ² / (2 u²)) |cos τ|^{1/u²} dτ`. -/
theorem I_cos_div_pow_four_eq {u s : ℝ} (hu : 0 < u) :
    I_cos u s / u ^ 4 =
      (2 / Real.pi) * ∫ τ in Ioi (Real.pi / 2),
        (1 / τ ^ 2) * (u⁻¹ * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) *
          |Real.cos τ| ^ (1 / u ^ 2)) := by
  unfold I_cos
  rw [abs_of_pos hu]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun τ : ℝ => Real.exp (-(s ^ 2 * (τ / u) ^ 2) / 2) * (|Real.cos τ| ^ (1 / u ^ 2) / (τ / u) ^ 2))
    (Real.pi / (2 * u)) hu
  have hpt : (fun t : ℝ => Real.exp (-(s ^ 2 * (u * t / u) ^ 2) / 2) *
      (|Real.cos (u * t)| ^ (1 / u ^ 2) / (u * t / u) ^ 2)) =
      fun t => Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 2) := by
    funext t; rw [mul_div_cancel_left₀ t hu.ne']
  have hlim : u * (Real.pi / (2 * u)) = Real.pi / 2 := by field_simp [hu.ne']
  rw [hpt, hlim, smul_eq_mul] at hsub
  rw [hsub]
  have hu4 : u ^ 4 ≠ 0 := (pow_pos hu 4).ne'
  have hpull : (2 / Real.pi) * u ^ 2 *
      (u⁻¹ * ∫ τ in Ioi (Real.pi / 2),
        Real.exp (-(s ^ 2 * (τ / u) ^ 2) / 2) * (|Real.cos τ| ^ (1 / u ^ 2) / (τ / u) ^ 2)) / u ^ 4 =
      (2 / Real.pi) * (u⁻¹ / u ^ 2 * ∫ τ in Ioi (Real.pi / 2),
        Real.exp (-(s ^ 2 * (τ / u) ^ 2) / 2) * (|Real.cos τ| ^ (1 / u ^ 2) / (τ / u) ^ 2)) := by
    field_simp [hu.ne']
  rw [hpull, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  have h1 : -(s ^ 2 * (τ / u) ^ 2) / 2 = -(s ^ 2 * τ ^ 2) / (2 * u ^ 2) := by
    field_simp [hu.ne']
  rw [h1]
  field_simp [hu.ne']

/-- Helper: `|cos(x + k π)| = |cos x|` for any integer `k`. -/
lemma abs_cos_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.cos (x + (k : ℝ) * Real.pi)| = |Real.cos x| := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h : x + ((m + m : ℤ) : ℝ) * Real.pi = x + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_int_mul_two_pi]
  · have h : x + ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (x + Real.pi) + (m : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, abs_neg]

/-- Energy lower bound on all higher cosine lobes `τ > π/2` (Theorem 4.1, eq. (1608)):
whenever `cos τ ≠ 0`, `u_mono(s)² ≤ s² τ² - 2 log |cos τ|`. -/
lemma lobe_energy_ge_u_mono_sq {s τ : ℝ} (hs : 0 < s) (hτ : Real.pi / 2 < τ)
    (hcos : Real.cos τ ≠ 0) :
    u_mono s ^ 2 ≤ s ^ 2 * τ ^ 2 - 2 * Real.log |Real.cos τ| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set k : ℤ := Int.floor ((τ + Real.pi / 2) / Real.pi)
  have hk_ge1 : (1 : ℤ) ≤ k := by
    refine Int.le_floor.mpr ?_
    rw [Int.cast_one, le_div_iff₀ hpi]; linarith
  have hk_le : (k : ℝ) ≤ (τ + Real.pi / 2) / Real.pi := Int.floor_le _
  have hk_gt : (τ + Real.pi / 2) / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  set z : ℝ := τ - (k : ℝ) * Real.pi
  have hz_lo : -(Real.pi / 2) ≤ z := by
    have := (le_div_iff₀ hpi).mp hk_le; dsimp [z]; linarith
  have hz_hi : z < Real.pi / 2 := by
    have := (div_lt_iff₀ hpi).mp hk_gt; dsimp [z]; linarith
  have hcos_eq : |Real.cos τ| = Real.cos z := by
    have hτz : τ = z + (k : ℝ) * Real.pi := by dsimp [z]; ring
    rw [hτz, abs_cos_add_int_mul_pi]
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨hz_lo, hz_hi.le⟩)
  have hz_lo_strict : -(Real.pi / 2) < z := by
    refine lt_of_le_of_ne hz_lo fun heq => ?_
    have hc0 : Real.cos z = 0 := by rw [← heq, Real.cos_neg, Real.cos_pi_div_two]
    have habs0 : |Real.cos τ| = 0 := hcos_eq.trans hc0
    exact hcos (abs_eq_zero.mp habs0)
  have hlog : Real.log |Real.cos τ| ≤ -(z ^ 2) / 2 := by
    rw [hcos_eq]
    have hlog' : Real.log (Real.cos |z|) ≤ -(|z| ^ 2) / 2 - |z| ^ 4 / 12 :=
      log_cos_le_neg_sq_div_two_sub_pow_four (abs_nonneg z) (abs_lt.mpr ⟨hz_lo_strict, hz_hi⟩)
    have hce : Real.cos |z| = Real.cos z := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_nonpos hz, Real.cos_neg]
    rw [hce, sq_abs] at hlog'
    have h4nn : 0 ≤ |z| ^ 4 := pow_nonneg (abs_nonneg z) 4
    linarith
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hτ_ge : Real.pi + z ≤ τ := by
    dsimp [z]; nlinarith [hpi]
  have hτ_pos : 0 < Real.pi + z := by linarith
  have hτ_sq : (Real.pi + z) ^ 2 ≤ τ ^ 2 := by nlinarith
  have h1s2 : 0 < 1 + s ^ 2 := by positivity
  have hquad : s ^ 2 * Real.pi ^ 2 / (1 + s ^ 2) ≤ s ^ 2 * (Real.pi + z) ^ 2 + z ^ 2 := by
    rw [div_le_iff₀ h1s2]
    nlinarith [sq_nonneg ((1 + s ^ 2) * z + s ^ 2 * Real.pi)]
  have hum : u_mono s ^ 2 = s ^ 2 * Real.pi ^ 2 / (1 + s ^ 2) := by
    unfold u_mono; rw [div_pow, mul_pow, Real.sq_sqrt h1s2.le]
  rw [hum]
  nlinarith [sq_nonneg s]

/-- **Theorem 4.1 Monotonicity of `u ↦ I_cos(u; s) / u⁴` on `(0, u_mono(s)]`:**
for every `s > 0`, `u ↦ I_cos(u; s) / u⁴` is strictly increasing on `(0, u_mono(s)]`. -/
theorem I_cos_div_pow_four_strictMonoOn {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (fun u => I_cos u s / u ^ 4) (Ioc 0 (u_mono s)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  dsimp only
  rw [I_cos_div_pow_four_eq hu₁.1, I_cos_div_pow_four_eq hu₂.1]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let g : ℝ → ℝ → ℝ := fun u τ =>
    (1 / τ ^ 2) * (u⁻¹ * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2))
  have hg_int : ∀ {u : ℝ}, 0 < u → IntegrableOn (g u) (Ioi (Real.pi / 2)) volume := by
    intro u hu
    have hexp : IntegrableOn (fun τ : ℝ => (u⁻¹ / (Real.pi / 2) ^ 2) *
        Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2)) (Ioi (Real.pi / 2)) volume :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < s ^ 2 / (2 * u ^ 2))).const_mul _).integrableOn
    have hmeas : AEStronglyMeasurable (g u) (volume.restrict (Ioi (Real.pi / 2))) := by
      have h1 : Continuous (fun τ : ℝ => |Real.cos τ| ^ (1 / u ^ 2)) :=
        Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
      have hcont : ContinuousOn (g u) (Ioi (Real.pi / 2)) :=
        ContinuousOn.mul
          (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
            (fun τ hτ => (sq_pos_of_pos ((by positivity : (0 : ℝ) < Real.pi / 2).trans hτ)).ne'))
          ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul h1.continuousOn)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine hexp.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => ?_)
    have hτpos : 0 < τ := (by positivity : (0 : ℝ) < Real.pi / 2).trans hτ
    have hrp_nn : 0 ≤ |Real.cos τ| ^ (1 / u ^ 2) := Real.rpow_nonneg (abs_nonneg _) _
    have hrp_le : |Real.cos τ| ^ (1 / u ^ 2) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hτ' : Real.pi / 2 < τ := hτ
    have hsq_le : 1 / τ ^ 2 ≤ 1 / (Real.pi / 2) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [hτ', Real.pi_pos])
    have heq : -(s ^ 2 * τ ^ 2) / (2 * u ^ 2) = -(s ^ 2 / (2 * u ^ 2)) * τ ^ 2 := by ring
    rw [heq]
    calc (1 / τ ^ 2) * (u⁻¹ * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) * |Real.cos τ| ^ (1 / u ^ 2))
        ≤ (1 / (Real.pi / 2) ^ 2) * (u⁻¹ * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) * 1) := by
          refine mul_le_mul hsq_le ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hrp_le (by positivity)
      _ = u⁻¹ / (Real.pi / 2) ^ 2 * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) := by ring
  -- Pointwise: `g u₁ τ ≤ g u₂ τ` everywhere on `τ > π/2`, and strictly `<` whenever `cos τ ≠ 0`:
  have hpt_strict : ∀ τ ∈ Ioi (Real.pi / 2), Real.cos τ ≠ 0 → g u₁ τ < g u₂ τ := by
    intro τ hτ hcos
    have hτpos : 0 < τ := (by positivity : (0 : ℝ) < Real.pi / 2).trans hτ
    set A : ℝ := s ^ 2 * τ ^ 2 / 2 - Real.log |Real.cos τ|
    have h2A : u_mono s ^ 2 ≤ 2 * A := by
      have := lobe_energy_ge_u_mono_sq hs hτ hcos; dsimp [A]; linarith
    have hrew : ∀ {u : ℝ}, 0 < u →
        u⁻¹ * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2) =
        u⁻¹ * Real.exp (-A / u ^ 2) := fun {u} hu => by
      have hcpos : 0 < |Real.cos τ| := abs_pos.mpr hcos
      rw [Real.rpow_def_of_pos hcpos, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [A]; field_simp [hu.ne']; ring
    dsimp only [g]
    rw [hrew hu₁.1, hrew hu₂.1]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    let φ : ℝ → ℝ := fun u => u⁻¹ * Real.exp (-A / u ^ 2)
    have hφ' : ∀ u ∈ Icc u₁ u₂,
        HasDerivAt φ (u⁻¹ ^ 4 * (2 * A - u ^ 2) * Real.exp (-A / u ^ 2)) u := by
      intro u hu
      have hupos : 0 < u := hu₁.1.trans_le hu.1
      have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hupos.ne'
      have harg : HasDerivAt (fun x : ℝ => -A / x ^ 2) (2 * A / u ^ 3) u := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        refine ((hasDerivAt_const u (-A)).div hsq (sq_pos_of_pos hupos).ne').congr_deriv ?_
        field_simp [hupos.ne']; ring
      have h2 := (Real.hasDerivAt_exp (-A / u ^ 2)).comp u harg
      refine (h1.mul h2).congr_deriv ?_
      simp only [Function.comp_apply]
      field_simp [hupos.ne']; ring
    have hcont : ContinuousOn φ (Icc u₁ u₂) :=
      fun u hu => (hφ' u hu).continuousAt.continuousWithinAt
    have hstrict := strictMonoOn_of_deriv_pos (convex_Icc u₁ u₂) hcont fun u hu => by
      rw [interior_Icc] at hu
      rw [(hφ' u ⟨hu.1.le, hu.2.le⟩).deriv]
      have hupos : 0 < u := hu₁.1.trans hu.1
      have hu_lt : u < u_mono s := hu.2.trans_le hu₂.2
      have h2Au : 0 < 2 * A - u ^ 2 := by
        have : u ^ 2 < u_mono s ^ 2 := by nlinarith
        linarith
      positivity
    exact hstrict ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  have hpt_le : ∀ τ ∈ Ioi (Real.pi / 2), g u₁ τ ≤ g u₂ τ := by
    intro τ hτ
    have hu1_pos : 0 < u₁ := hu₁.1
    have hu2_pos : 0 < u₂ := hu₂.1
    by_cases hcos : Real.cos τ = 0
    · dsimp only [g]; rw [hcos, abs_zero, Real.zero_rpow (by positivity),
        Real.zero_rpow (by positivity)]
      simp
    · exact (hpt_strict τ hτ hcos).le
  -- Strictly positive integral difference on the compact subinterval `[3π/4, 5π/4] ⊂ (π/2, ∞)`:
  have hsub_le : Icc (3 * Real.pi / 4) (5 * Real.pi / 4) ⊆ Ioi (Real.pi / 2) := fun τ hτ => by
    simp only [Set.mem_Ioi]; linarith [hτ.1, Real.pi_pos]
  have hcos_ne : ∀ τ ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4), Real.cos τ ≠ 0 := by
    intro τ hτ
    have hneg : Real.cos τ < 0 := by
      have hshift : Real.cos τ = -Real.cos (τ - Real.pi) := by
        rw [Real.cos_sub_pi]; ring
      rw [hshift]
      have hpos : 0 < Real.cos (τ - Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, Real.pi_pos], by linarith [hτ.2, Real.pi_pos]⟩
      linarith
    exact hneg.ne
  have hcont_diff : ContinuousOn (fun τ => g u₂ τ - g u₁ τ) (Icc (3 * Real.pi / 4) (5 * Real.pi / 4)) := by
    have hcg : ∀ {u : ℝ}, 0 < u → ContinuousOn (g u) (Icc (3 * Real.pi / 4) (5 * Real.pi / 4)) := by
      intro u hu
      have h1 : Continuous (fun τ : ℝ => |Real.cos τ| ^ (1 / u ^ 2)) :=
        Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
      exact ContinuousOn.mul
        (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
          (fun τ hτ => (sq_pos_of_pos (by linarith [hτ.1, Real.pi_pos])).ne'))
        ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul h1.continuousOn)
    exact (hcg hu₂.1).sub (hcg hu₁.1)
  have hne_icc : (Icc (3 * Real.pi / 4) (5 * Real.pi / 4)).Nonempty :=
    ⟨Real.pi, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_icc hcont_diff
  set c : ℝ := g u₂ τ₀ - g u₁ τ₀
  have hc_pos : 0 < c := sub_pos.mpr (hpt_strict τ₀ (hsub_le hτ₀) (hcos_ne τ₀ hτ₀))
  have hdiff_int : IntegrableOn (fun τ => g u₂ τ - g u₁ τ) (Ioi (Real.pi / 2)) volume :=
    (hg_int hu₂.1).sub (hg_int hu₁.1)
  have hpos_int : 0 < ∫ τ in Ioi (Real.pi / 2), (g u₂ τ - g u₁ τ) := by
    calc 0 < c * (5 * Real.pi / 4 - 3 * Real.pi / 4) := mul_pos hc_pos (by linarith [Real.pi_pos])
      _ = ∫ _τ in Icc (3 * Real.pi / 4) (5 * Real.pi / 4), c := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]),
            mul_comm]
      _ ≤ ∫ τ in Icc (3 * Real.pi / 4) (5 * Real.pi / 4), (g u₂ τ - g u₁ τ) := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (hdiff_int.mono_set hsub_le) measurableSet_Icc fun τ hτ => hmin hτ
      _ ≤ ∫ τ in Ioi (Real.pi / 2), (g u₂ τ - g u₁ τ) :=
          setIntegral_mono_set hdiff_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => sub_nonneg.mpr (hpt_le τ hτ))
            (Eventually.of_forall hsub_le)
  rw [integral_sub (hg_int hu₂.1) (hg_int hu₁.1)] at hpos_int
  linarith

/-! ## 7. Witness-Driven Free-`s` Bound and Coupled Section Rows (Rows 98, 115–132) -/

/-- Free-`s` witness soundness: for any bounded `h` (`|h| ≤ 1`) and Rademacher sum `L = ∑ aᵢ xᵢ`
with `w = ∑ aᵢ² > 0`, `E[h L] = w`, `max |aᵢ| / √w ≤ δ`, and witness `g_ub` satisfying
`∀ u ∈ (0, δ], g_fk u s ≤ g_ub`:
`w^{5/2} - (a₀ + A_free δ s) w² ≤ g_ub * ∑ aᵢ⁴`. -/
theorem free_s_S4_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → ℝ) (a : ι → ℝ) {δ s g_ub : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hw : 0 < pow_sum a 2)
    (hbd : ∀ x, |h x| ≤ 1) (hcorr : E (fun x => h x * radSum a x) = pow_sum a 2)
    (hcap : ∀ i, |a i| / Real.sqrt (pow_sum a 2) ≤ δ)
    (hg : ∀ u, 0 < u → u ≤ δ → g_fk u s ≤ g_ub) :
    pow_sum a 2 ^ 2 * Real.sqrt (pow_sum a 2) - (a0 + A_free δ s) * pow_sum a 2 ^ 2 ≤
      g_ub * pow_sum a 4 := by
  set w := pow_sum a 2
  set sw := Real.sqrt w
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw
  have hsw2 : sw ^ 2 = w := Real.sq_sqrt hw.le
  let u : ι → ℝ := fun i => a i / sw
  have hunorm : ∑ i : ι, u i ^ 2 = 1 := by
    have : ∑ i : ι, (a i / sw) ^ 2 = (∑ i : ι, a i ^ 2) / sw ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => div_pow _ _ 2
    rw [this, hsw2]; exact div_self hw.ne'
  have hucap : ∀ i, |u i| ≤ δ := fun i => by
    dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hcap i
  have hE_ge : sw ≤ E (fun x => |radSum u x|) := by
    have hrad : ∀ x, radSum u x = radSum a x / sw := fun x => by
      unfold radSum; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; ring
    have h1 : E (fun x => h x * radSum u x) = sw := by
      have : (fun x => h x * radSum u x) = fun x => (1 / sw) * (h x * radSum a x) :=
        funext fun x => by rw [hrad x]; ring
      rw [this, E_smul, hcorr]
      field_simp [hsw.ne']; linarith [hsw2]
    rw [← h1]
    refine E_mono fun x => ?_
    calc h x * radSum u x ≤ |h x * radSum u x| := le_abs_self _
      _ = |h x| * |radSum u x| := abs_mul _ _
      _ ≤ 1 * |radSum u x| := mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)
      _ = |radSum u x| := one_mul _
  have hfk := fourier_khintchine_bound_support u hδ hs hunorm hucap
  have hsum_le : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (I_body (u i) s + I_cos (u i) s) ≤
      g_ub * (pow_sum a 4 / w ^ 2) := by
    have hstep : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (I_body (u i) s + I_cos (u i) s) ≤
        ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), g_ub * u i ^ 4 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < |u i| := abs_pos.mpr hne
      have hgi := hg |u i| hpos (hucap i)
      have heven : g_fk |u i| s = g_fk (u i) s := by
        unfold g_fk
        rcases le_total 0 (u i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, I_body_even, I_cos_even, show (-u i) ^ 4 = u i ^ 4 by ring]
      rw [heven] at hgi
      unfold g_fk at hgi
      have h4 : 0 < u i ^ 4 := by positivity
      exact (div_le_iff₀ h4).mp hgi
    refine hstep.trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    have hfull : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i ^ 4 = ∑ i : ι, u i ^ 4 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have : u i = 0 := by simpa using hi
      simp [this]
    rw [hfull]
    unfold pow_sum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
  have hcomb : sw ≤ a0 + A_free δ s + g_ub * (pow_sum a 4 / w ^ 2) := by
    unfold A_free; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg w)
  have hrhs : w ^ 2 * (a0 + A_free δ s + g_ub * (pow_sum a 4 / w ^ 2)) =
      (a0 + A_free δ s) * w ^ 2 + g_ub * pow_sum a 4 := by
    field_simp [hw.ne']
  linarith

namespace FourierSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FourierSection ι)

/-- Applying Theorem 4.1 to the positive odd-symmetrization `F̃_+` with `w_+ = β² + v + W₁(d) + Δ`. -/
theorem khintchine_FtildePos {δ s g_ub : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hw : 0 < S.wPos)
    (hcap : ∀ o : Option ι, |S.coeffPos o| / Real.sqrt S.wPos ≤ δ)
    (hg : ∀ u, 0 < u → u ≤ δ → g_fk u s ≤ g_ub) :
    S.wPos ^ 2 * Real.sqrt S.wPos - (a0 + A_free δ s) * S.wPos ^ 2 ≤
      g_ub * pow_sum S.coeffPos 4 := by
  have h := free_s_S4_lower_bound S.FtildePos S.coeffPos hδ hs
    (by rw [S.sum_coeffPos_sq]; exact hw)
    (fun y => by rcases S.FtildePos_boolean y with h1 | h1 <;> rw [h1] <;> norm_num)
    (by rw [S.sum_coeffPos_sq]; exact S.E_FtildePos_mul_radSum)
    (by rw [S.sum_coeffPos_sq]; exact hcap) hg
  rwa [S.sum_coeffPos_sq] at h

/-- Applying Theorem 4.1 to the negative odd-symmetrization `F̃_-` with `w_- = β² + v + W₁(d) - Δ`. -/
theorem khintchine_FtildeNeg {δ s g_ub : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hw : 0 < S.wNeg)
    (hcap : ∀ o : Option ι, |S.coeffNeg o| / Real.sqrt S.wNeg ≤ δ)
    (hg : ∀ u, 0 < u → u ≤ δ → g_fk u s ≤ g_ub) :
    S.wNeg ^ 2 * Real.sqrt S.wNeg - (a0 + A_free δ s) * S.wNeg ^ 2 ≤
      g_ub * pow_sum S.coeffNeg 4 := by
  have h := free_s_S4_lower_bound S.FtildeNeg S.coeffNeg hδ hs
    (by rw [S.sum_coeffNeg_sq]; exact hw)
    (fun y => by rcases S.FtildeNeg_boolean y with h1 | h1 <;> rw [h1] <;> norm_num)
    (by rw [S.sum_coeffNeg_sq]; exact S.E_FtildeNeg_mul_radSum)
    (by rw [S.sum_coeffNeg_sq]; exact hcap) hg
  rwa [S.sum_coeffNeg_sq] at h

/-! ### Spectral Inequalities for `b = T_r d` (Rows 98, 115, 116) -/

private lemma finset_univ_split_012 {α : Type*} [Fintype α] [DecidableEq α] :
    (Finset.univ : Finset (Finset α)) =
      (({∅} : Finset (Finset α)) ∪ Finset.univ.image (fun i : α => ({i} : Finset α))) ∪
        Finset.univ.filter (fun T : Finset α => 2 ≤ T.card) := by
  ext T
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, true_and, true_iff]
  rcases Nat.lt_or_ge T.card 2 with hlt | hge
  · left
    interval_cases hc : T.card
    · left; exact Finset.card_eq_zero.mp hc
    · right; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨i, rfl⟩
  · right; exact hge

private lemma parseval_d_split :
    S.β = S.β ^ 2 + S.W1d +
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), fc S.d T ^ 2 := by
  have hparseval : ∑ T : Finset ι, fc S.d T ^ 2 = S.β := by
    have h := plancherel S.d S.d
    have hsq : (fun z => S.d z * S.d z) = fun z => S.d z ^ 2 := funext fun z => by ring
    rw [hsq, S.E_d_sq] at h
    rw [h]; exact Finset.sum_congr rfl fun T _ => by ring
  conv_lhs => rw [← hparseval]
  let S0 : Finset (Finset ι) := {∅}
  let S1 : Finset (Finset ι) := Finset.univ.image (fun i : ι => ({i} : Finset ι))
  let S2 : Finset (Finset ι) := Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro T h0 h1
    rw [Finset.mem_singleton] at h0; subst h0
    rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
    exact Finset.singleton_ne_empty i hi
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro T h01 h2
    have hc : 2 ≤ T.card := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rw [Finset.mem_singleton] at h0; subst h0; simp at hc
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; simp at hc
  have hsum0 : ∑ T ∈ S0, fc S.d T ^ 2 = S.β ^ 2 := by
    simp [S0, fc_empty, β]
  have hsum1 : ∑ T ∈ S1, fc S.d T ^ 2 = S.W1d := by
    unfold S1 W1d pow_sum dh
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  conv_lhs => rw [finset_univ_split_012]
  change ∑ T ∈ (S0 ∪ S1) ∪ S2, fc S.d T ^ 2 = _
  rw [Finset.sum_union hdisj01_2, Finset.sum_union hdisj01, hsum0, hsum1]

private lemma E_Td_sq_eq (r : ℝ) :
    E (fun z => T r S.d z ^ 2) =
      S.β ^ 2 + r ^ 2 * S.W1d +
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), r ^ (2 * T.card) * fc S.d T ^ 2 := by
  have hpl : E (fun z => T r S.d z ^ 2) = ∑ T : Finset ι, r ^ (2 * T.card) * fc S.d T ^ 2 := by
    have hsq : (fun z => T r S.d z ^ 2) = fun z => T r S.d z * T r S.d z := funext fun z => sq _
    rw [hsq, plancherel]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [fc_T, show 2 * T.card = T.card + T.card by omega, pow_add]; ring
  rw [hpl]
  let S0 : Finset (Finset ι) := {∅}
  let S1 : Finset (Finset ι) := Finset.univ.image (fun i : ι => ({i} : Finset ι))
  let S2 : Finset (Finset ι) := Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro T h0 h1
    rw [Finset.mem_singleton] at h0; subst h0
    rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
    exact Finset.singleton_ne_empty i hi
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro T h01 h2
    have hc : 2 ≤ T.card := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rw [Finset.mem_singleton] at h0; subst h0; simp at hc
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; simp at hc
  conv_lhs => rw [finset_univ_split_012]
  change ∑ T ∈ (S0 ∪ S1) ∪ S2, r ^ (2 * T.card) * fc S.d T ^ 2 = _
  rw [Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
  have hsum0 : ∑ T ∈ S0, r ^ (2 * T.card) * fc S.d T ^ 2 = S.β ^ 2 := by
    simp [S0, fc_empty, β]
  have hsum1 : ∑ T ∈ S1, r ^ (2 * T.card) * fc S.d T ^ 2 = r ^ 2 * S.W1d := by
    unfold S1 W1d pow_sum dh
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [hsum0, hsum1]

private lemma E_d_Td_eq (r : ℝ) :
    E (fun z => S.d z * T r S.d z) =
      S.β ^ 2 + r * S.W1d +
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), r ^ T.card * fc S.d T ^ 2 := by
  have hpl : E (fun z => S.d z * T r S.d z) = ∑ T : Finset ι, r ^ T.card * fc S.d T ^ 2 := by
    rw [plancherel]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [fc_T]; ring
  rw [hpl]
  let S0 : Finset (Finset ι) := {∅}
  let S1 : Finset (Finset ι) := Finset.univ.image (fun i : ι => ({i} : Finset ι))
  let S2 : Finset (Finset ι) := Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro T h0 h1
    rw [Finset.mem_singleton] at h0; subst h0
    rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
    exact Finset.singleton_ne_empty i hi
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro T h01 h2
    have hc : 2 ≤ T.card := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rw [Finset.mem_singleton] at h0; subst h0; simp at hc
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; simp at hc
  conv_lhs => rw [finset_univ_split_012]
  change ∑ T ∈ (S0 ∪ S1) ∪ S2, r ^ T.card * fc S.d T ^ 2 = _
  rw [Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
  have hsum0 : ∑ T ∈ S0, r ^ T.card * fc S.d T ^ 2 = S.β ^ 2 := by
    simp [S0, fc_empty, β]
  have hsum1 : ∑ T ∈ S1, r ^ T.card * fc S.d T ^ 2 = r * S.W1d := by
    unfold S1 W1d pow_sum dh
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [hsum0, hsum1]

/-- **Row 98 (Spectral `b²` bound, Section 4.1):** uniformly for `0 ≤ r ≤ r₀ ≤ 1`,
`E[(T_r d)²] ≤ (1 - r₀⁴) β² + r₀⁴ β + (r₀² - r₀⁴) W₁(d)`. -/
theorem row98_b_sq {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1) :
    E (fun z => T r S.d z ^ 2) ≤ (1 - r₀ ^ 4) * S.β ^ 2 + r₀ ^ 4 * S.β + (r₀ ^ 2 - r₀ ^ 4) * S.W1d := by
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have hr1 : r ≤ 1 := hrr0.trans hr01
  have hhigh : ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), r ^ (2 * T.card) * fc S.d T ^ 2 ≤
      r₀ ^ 4 * ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), fc S.d T ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    have hc : 4 ≤ 2 * T.card := by have := (Finset.mem_filter.mp hT).2; omega
    have hp : r ^ (2 * T.card) ≤ r₀ ^ 4 :=
      (pow_le_pow_of_le_one hr0 hr1 hc).trans (pow_le_pow_left₀ hr0 hrr0 4)
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have hW1_nn : 0 ≤ S.W1d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr2 : r ^ 2 * S.W1d ≤ r₀ ^ 2 * S.W1d :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hrr0 2) hW1_nn
  rw [S.E_Td_sq_eq r]
  have hps : ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), fc S.d T ^ 2 =
      S.β - S.β ^ 2 - S.W1d := by linarith [S.parseval_d_split]
  rw [hps] at hhigh
  linarith

/-- **Row 98 (Tilted linearized form):** given `β ∈ [B_-, B_+]` and
`W₁(d) + g_{B,w}(β - B_-) + g_{V,w}(v - V_-) ≤ w1d_max`. -/
theorem row98_tilted {r r₀ B_lo B_hi V_lo g_Bw g_Vw w1d_max : ℝ}
    (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hw1d : S.W1d + g_Bw * (S.β - B_lo) + g_Vw * (S.v - V_lo) ≤ w1d_max) :
    E (fun z => T r S.d z ^ 2 - ((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) * S.d z +
        (r₀ ^ 2 - r₀ ^ 4) * (g_Bw * S.d z + g_Vw * S.Y z ^ 2)) ≤
      -(1 - r₀ ^ 4) * (B_lo * B_hi) +
        (r₀ ^ 2 - r₀ ^ 4) * (w1d_max + g_Bw * B_lo + g_Vw * V_lo) := by
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have h1r4 : 0 ≤ 1 - r₀ ^ 4 := by nlinarith [pow_le_one₀ hr0_nn hr01 (n := 4)]
  have hr24 : 0 ≤ r₀ ^ 2 - r₀ ^ 4 := by
    have : r₀ ^ 4 = r₀ ^ 2 * r₀ ^ 2 := by ring
    nlinarith [sq_nonneg r₀, pow_le_one₀ hr0_nn hr01 (n := 2)]
  have hβ2 : S.β ^ 2 ≤ (B_lo + B_hi) * S.β - B_lo * B_hi := by nlinarith
  have hY2 : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.a
  have hlin : E (fun z => T r S.d z ^ 2 - ((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) * S.d z +
        (r₀ ^ 2 - r₀ ^ 4) * (g_Bw * S.d z + g_Vw * S.Y z ^ 2)) =
      E (fun z => T r S.d z ^ 2) - ((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) * S.β +
        (r₀ ^ 2 - r₀ ^ 4) * (g_Bw * S.β + g_Vw * S.v) := by
    have hrew : (fun z => T r S.d z ^ 2 - ((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) * S.d z +
          (r₀ ^ 2 - r₀ ^ 4) * (g_Bw * S.d z + g_Vw * S.Y z ^ 2)) =
        fun z => T r S.d z ^ 2 +
          (-((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) + (r₀ ^ 2 - r₀ ^ 4) * g_Bw) * S.d z +
          ((r₀ ^ 2 - r₀ ^ 4) * g_Vw) * S.Y z ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, hY2]; unfold β; ring
  rw [hlin]
  have h98 := S.row98_b_sq hr0 hrr0 hr01
  nlinarith

/-- **Row 115 (Spectral `b² - r₀² d b` bound, Section 4.1):** uniformly for `0 ≤ r ≤ r₀ ≤ 1`,
`E[(T_r d)² - r₀² d (T_r d)] ≤ (1 - r₀²) β² + r₀² (1 - r₀) W₁(d)`. -/
theorem row115_b_sq_sub_r02_db {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1) :
    E (fun z => T r S.d z ^ 2 - r₀ ^ 2 * (S.d z * T r S.d z)) ≤
      (1 - r₀ ^ 2) * S.β ^ 2 + r₀ ^ 2 * (1 - r₀) * S.W1d := by
  have hrew : (fun z => T r S.d z ^ 2 - r₀ ^ 2 * (S.d z * T r S.d z)) =
      fun z => T r S.d z ^ 2 + (-(r₀ ^ 2)) * (S.d z * T r S.d z) := funext fun z => by ring
  rw [hrew, E_add, E_smul, S.E_Td_sq_eq r, S.E_d_Td_eq r]
  have hhigh_le : ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card),
      (r ^ (2 * T.card) - r₀ ^ 2 * r ^ T.card) * fc S.d T ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun T hT => ?_
    have hc : 2 ≤ T.card := (Finset.mem_filter.mp hT).2
    have hr1 : r ≤ 1 := hrr0.trans hr01
    have hp : r ^ T.card ≤ r₀ ^ 2 :=
      (pow_le_pow_of_le_one hr0 hr1 hc).trans (pow_le_pow_left₀ hr0 hrr0 2)
    have hmul : r ^ (2 * T.card) - r₀ ^ 2 * r ^ T.card = r ^ T.card * (r ^ T.card - r₀ ^ 2) := by
      rw [show 2 * T.card = T.card + T.card by omega, pow_add]; ring
    rw [hmul]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0 _) (by linarith))
      (sq_nonneg _)
  have hsum_diff :
      (∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), r ^ (2 * T.card) * fc S.d T ^ 2) -
      r₀ ^ 2 * ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), r ^ T.card * fc S.d T ^ 2 =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card),
        (r ^ (2 * T.card) - r₀ ^ 2 * r ^ T.card) * fc S.d T ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun T _ => by ring
  have hW1_coef : r ^ 2 - r₀ ^ 2 * r ≤ r₀ ^ 2 * (1 - r₀) := by
    have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
    have : r * (r - r₀ ^ 2) ≤ r₀ * (r₀ - r₀ ^ 2) := by
      rcases le_or_gt r (r₀ ^ 2) with h | h
      · have hL : r * (r - r₀ ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith)
        have hR : 0 ≤ r₀ * (r₀ - r₀ ^ 2) := mul_nonneg hr0_nn (by nlinarith)
        linarith
      · nlinarith
    linarith
  have hW1_nn : 0 ≤ S.W1d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1_le : (r ^ 2 - r₀ ^ 2 * r) * S.W1d ≤ r₀ ^ 2 * (1 - r₀) * S.W1d :=
    mul_le_mul_of_nonneg_right hW1_coef hW1_nn
  linarith

/-- **Row 116 (Spectral `d b` bound, Section 4.1):** uniformly for `0 ≤ r ≤ r₀ ≤ 1`,
`E[d (T_r d)] ≤ (1 - r₀²) β² + r₀² β + (r₀ - r₀²) W₁(d)`. -/
theorem row116_db {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1) :
    E (fun z => S.d z * T r S.d z) ≤
      (1 - r₀ ^ 2) * S.β ^ 2 + r₀ ^ 2 * S.β + (r₀ - r₀ ^ 2) * S.W1d := by
  have hr1 : r ≤ 1 := hrr0.trans hr01
  have hhigh : ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), r ^ T.card * fc S.d T ^ 2 ≤
      r₀ ^ 2 * ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), fc S.d T ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    have hc : 2 ≤ T.card := (Finset.mem_filter.mp hT).2
    have hp : r ^ T.card ≤ r₀ ^ 2 :=
      (pow_le_pow_of_le_one hr0 hr1 hc).trans (pow_le_pow_left₀ hr0 hrr0 2)
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have hW1_nn : 0 ≤ S.W1d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr1_le : r * S.W1d ≤ r₀ * S.W1d := mul_le_mul_of_nonneg_right hrr0 hW1_nn
  rw [S.E_d_Td_eq r]
  have hps : ∑ T ∈ Finset.univ.filter (fun T : Finset ι => 2 ≤ T.card), fc S.d T ^ 2 =
      S.β - S.β ^ 2 - S.W1d := by linarith [S.parseval_d_split]
  rw [hps] at hhigh
  linarith

/-- **Row 117 (`E[Y⁴]` bound from tilted `2 S₄(c)` lower bound, Section 4.1):**
from `2 S₄(c) ≥ d0_min + g_{B,d}(β - B_-) + g_{V,d}(v - V_-)` and `v ∈ [V_-, V_+]`. -/
theorem row117_EY4 {B_lo V_lo V_hi g_Bd g_Vd d0_min : ℝ}
    (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hd0 : d0_min + g_Bd * (S.β - B_lo) + g_Vd * (S.v - V_lo) ≤ 2 * S.S4c) :
    E (fun z => S.Y z ^ 4 - 3 * (V_lo + V_hi) * S.Y z ^ 2 + g_Bd * S.d z + g_Vd * S.Y z ^ 2) ≤
      -3 * V_lo * V_hi - d0_min + g_Bd * B_lo + g_Vd * V_lo := by
  have hv2 : S.v ^ 2 ≤ (V_lo + V_hi) * S.v - V_lo * V_hi := by nlinarith
  have hY2 : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.a
  have hY4 : E (fun z => S.Y z ^ 4) = 3 * S.v ^ 2 - 2 * S.S4c := S.E_Y_pow_four
  have hrew : (fun z => S.Y z ^ 4 - 3 * (V_lo + V_hi) * S.Y z ^ 2 + g_Bd * S.d z + g_Vd * S.Y z ^ 2) =
      fun z => S.Y z ^ 4 + (-3 * (V_lo + V_hi) + g_Vd) * S.Y z ^ 2 + g_Bd * S.d z :=
    funext fun z => by ring
  rw [hrew, E_add, E_add, E_smul, E_smul, hY4, hY2]
  change (3 * S.v ^ 2 - 2 * S.S4c) + (-3 * (V_lo + V_hi) + g_Vd) * S.v + g_Bd * S.β ≤ _
  linarith

/-- **Coupled `(W₁(d), E[Y⁴])` inequality (Section 4.1, item (3)):**
for any slope `m_s` (e.g. `2/5, 4/5, 7/5, 11/5, 7/2`) with
`m_s W₁(d) - 2 S₄(c) + g_{B,s}(β - B_-) + g_{V,s}(v - V_-) ≤ B_s`. -/
theorem coupled_EY4_W1d {B_lo V_lo V_hi m_s g_Bs g_Vs B_s : ℝ}
    (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcoup : m_s * S.W1d - 2 * S.S4c + g_Bs * (S.β - B_lo) + g_Vs * (S.v - V_lo) ≤ B_s) :
    m_s * S.W1d + (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
        g_Bs * (S.β - B_lo) + g_Vs * (S.v - V_lo) ≤
      B_s - 3 * V_lo * V_hi := by
  have hv2 : S.v ^ 2 ≤ (V_lo + V_hi) * S.v - V_lo * V_hi := by nlinarith
  rw [S.E_Y_pow_four]
  linarith

/-- **Rows 118–132 (Coupled substitution into Row 115, `b² - r₀² d b`):**
eliminates `W₁(d)` using slope `m_s > 0` into Row 115 uniformly for `r ∈ [0, r₀]`. -/
theorem rows118_132_coupled_115 {r r₀ B_lo B_hi V_lo V_hi m_s g_Bs g_Vs B_s : ℝ}
    (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1) (hm : 0 < m_s)
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcoup : m_s * S.W1d - 2 * S.S4c + g_Bs * (S.β - B_lo) + g_Vs * (S.v - V_lo) ≤ B_s) :
    let α := r₀ ^ 2 * (1 - r₀) / m_s
    E (fun z => (T r S.d z ^ 2 - r₀ ^ 2 * (S.d z * T r S.d z)) -
        (1 - r₀ ^ 2) * (B_lo + B_hi) * S.d z +
        α * (S.Y z ^ 4 - 3 * (V_lo + V_hi) * S.Y z ^ 2 + g_Bs * S.d z + g_Vs * S.Y z ^ 2)) ≤
      -(1 - r₀ ^ 2) * (B_lo * B_hi) + α * (B_s - 3 * V_lo * V_hi + g_Bs * B_lo + g_Vs * V_lo) := by
  intro α
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have hα_nn : 0 ≤ α := div_nonneg (mul_nonneg (sq_nonneg r₀) (by linarith)) hm.le
  have h1r2 : 0 ≤ 1 - r₀ ^ 2 := by nlinarith
  have hβ2 : S.β ^ 2 ≤ (B_lo + B_hi) * S.β - B_lo * B_hi := by nlinarith
  have h115 := S.row115_b_sq_sub_r02_db hr0 hrr0 hr01
  have hcp := S.coupled_EY4_W1d hVlo hVhi hcoup
  have hY2 : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.a
  have hrew : (fun z => (T r S.d z ^ 2 - r₀ ^ 2 * (S.d z * T r S.d z)) -
        (1 - r₀ ^ 2) * (B_lo + B_hi) * S.d z +
        α * (S.Y z ^ 4 - 3 * (V_lo + V_hi) * S.Y z ^ 2 + g_Bs * S.d z + g_Vs * S.Y z ^ 2)) =
      fun z => (T r S.d z ^ 2 - r₀ ^ 2 * (S.d z * T r S.d z)) +
        (-(1 - r₀ ^ 2) * (B_lo + B_hi) + α * g_Bs) * S.d z +
        α * S.Y z ^ 4 + (α * (-3 * (V_lo + V_hi) + g_Vs)) * S.Y z ^ 2 := funext fun z => by ring
  rw [hrew, E_add, E_add, E_add, E_smul, E_smul, E_smul, hY2]
  have hαm : α * m_s = r₀ ^ 2 * (1 - r₀) := div_mul_cancel₀ _ hm.ne'
  have hmul_cp := mul_le_mul_of_nonneg_left hcp hα_nn
  have hβ_mul : (1 - r₀ ^ 2) * S.β ^ 2 ≤ (1 - r₀ ^ 2) * ((B_lo + B_hi) * S.β - B_lo * B_hi) :=
    mul_le_mul_of_nonneg_left hβ2 h1r2
  have hmul_cp' : r₀ ^ 2 * (1 - r₀) * S.W1d + α * (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
      α * g_Bs * (S.β - B_lo) + α * g_Vs * (S.v - V_lo) ≤ α * (B_s - 3 * V_lo * V_hi) := by
    have hrew_cp : α * (m_s * S.W1d + (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
        g_Bs * (S.β - B_lo) + g_Vs * (S.v - V_lo)) =
        (α * m_s) * S.W1d + α * (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
        α * g_Bs * (S.β - B_lo) + α * g_Vs * (S.v - V_lo) := by ring
    rw [hrew_cp, hαm] at hmul_cp
    exact hmul_cp
  change E (fun z => T r S.d z ^ 2 - r₀ ^ 2 * (S.d z * T r S.d z)) +
      (-(1 - r₀ ^ 2) * (B_lo + B_hi) + α * g_Bs) * S.β +
      α * E (fun z => S.Y z ^ 4) + α * (-3 * (V_lo + V_hi) + g_Vs) * S.v ≤ _
  linarith

/-- **Rows 118–132 (Coupled substitution into Row 98, `b²`):**
eliminates `W₁(d)` using slope `m_s > 0` into Row 98 uniformly for `r ∈ [0, r₀]`. -/
theorem rows118_132_coupled_98 {r r₀ B_lo B_hi V_lo V_hi m_s g_Bs g_Vs B_s : ℝ}
    (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1) (hm : 0 < m_s)
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcoup : m_s * S.W1d - 2 * S.S4c + g_Bs * (S.β - B_lo) + g_Vs * (S.v - V_lo) ≤ B_s) :
    let α := (r₀ ^ 2 - r₀ ^ 4) / m_s
    E (fun z => T r S.d z ^ 2 - ((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) * S.d z +
        α * (S.Y z ^ 4 - 3 * (V_lo + V_hi) * S.Y z ^ 2 + g_Bs * S.d z + g_Vs * S.Y z ^ 2)) ≤
      -(1 - r₀ ^ 4) * (B_lo * B_hi) + α * (B_s - 3 * V_lo * V_hi + g_Bs * B_lo + g_Vs * V_lo) := by
  intro α
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have hr24 : 0 ≤ r₀ ^ 2 - r₀ ^ 4 := by
    have : r₀ ^ 4 = r₀ ^ 2 * r₀ ^ 2 := by ring
    nlinarith [sq_nonneg r₀, pow_le_one₀ hr0_nn hr01 (n := 2)]
  have hα_nn : 0 ≤ α := div_nonneg hr24 hm.le
  have h1r4 : 0 ≤ 1 - r₀ ^ 4 := by nlinarith [pow_le_one₀ hr0_nn hr01 (n := 4)]
  have hβ2 : S.β ^ 2 ≤ (B_lo + B_hi) * S.β - B_lo * B_hi := by nlinarith
  have h98 := S.row98_b_sq hr0 hrr0 hr01
  have hcp := S.coupled_EY4_W1d hVlo hVhi hcoup
  have hY2 : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.a
  have hrew : (fun z => T r S.d z ^ 2 - ((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) * S.d z +
        α * (S.Y z ^ 4 - 3 * (V_lo + V_hi) * S.Y z ^ 2 + g_Bs * S.d z + g_Vs * S.Y z ^ 2)) =
      fun z => T r S.d z ^ 2 +
        (-((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) + α * g_Bs) * S.d z +
        α * S.Y z ^ 4 + (α * (-3 * (V_lo + V_hi) + g_Vs)) * S.Y z ^ 2 := funext fun z => by ring
  rw [hrew, E_add, E_add, E_add, E_smul, E_smul, E_smul, hY2]
  have hαm : α * m_s = r₀ ^ 2 - r₀ ^ 4 := div_mul_cancel₀ _ hm.ne'
  have hmul_cp := mul_le_mul_of_nonneg_left hcp hα_nn
  have hβ_mul : (1 - r₀ ^ 4) * S.β ^ 2 ≤ (1 - r₀ ^ 4) * ((B_lo + B_hi) * S.β - B_lo * B_hi) :=
    mul_le_mul_of_nonneg_left hβ2 h1r4
  have hmul_cp' : (r₀ ^ 2 - r₀ ^ 4) * S.W1d + α * (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
      α * g_Bs * (S.β - B_lo) + α * g_Vs * (S.v - V_lo) ≤ α * (B_s - 3 * V_lo * V_hi) := by
    have hrew_cp : α * (m_s * S.W1d + (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
        g_Bs * (S.β - B_lo) + g_Vs * (S.v - V_lo)) =
        (α * m_s) * S.W1d + α * (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
        α * g_Bs * (S.β - B_lo) + α * g_Vs * (S.v - V_lo) := by ring
    rw [hrew_cp, hαm] at hmul_cp
    exact hmul_cp
  change E (fun z => T r S.d z ^ 2) +
      (-((1 - r₀ ^ 4) * (B_lo + B_hi) + r₀ ^ 4) + α * g_Bs) * S.β +
      α * E (fun z => S.Y z ^ 4) + α * (-3 * (V_lo + V_hi) + g_Vs) * S.v ≤ _
  linarith

/-- **Rows 118–132 (Coupled substitution into Row 116, `d b`):**
eliminates `W₁(d)` using slope `m_s > 0` into Row 116 uniformly for `r ∈ [0, r₀]`. -/
theorem rows118_132_coupled_116 {r r₀ B_lo B_hi V_lo V_hi m_s g_Bs g_Vs B_s : ℝ}
    (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1) (hm : 0 < m_s)
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcoup : m_s * S.W1d - 2 * S.S4c + g_Bs * (S.β - B_lo) + g_Vs * (S.v - V_lo) ≤ B_s) :
    let α := (r₀ - r₀ ^ 2) / m_s
    E (fun z => S.d z * T r S.d z - ((1 - r₀ ^ 2) * (B_lo + B_hi) + r₀ ^ 2) * S.d z +
        α * (S.Y z ^ 4 - 3 * (V_lo + V_hi) * S.Y z ^ 2 + g_Bs * S.d z + g_Vs * S.Y z ^ 2)) ≤
      -(1 - r₀ ^ 2) * (B_lo * B_hi) + α * (B_s - 3 * V_lo * V_hi + g_Bs * B_lo + g_Vs * V_lo) := by
  intro α
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have hr12 : 0 ≤ r₀ - r₀ ^ 2 := by nlinarith
  have hα_nn : 0 ≤ α := div_nonneg hr12 hm.le
  have h1r2 : 0 ≤ 1 - r₀ ^ 2 := by nlinarith
  have hβ2 : S.β ^ 2 ≤ (B_lo + B_hi) * S.β - B_lo * B_hi := by nlinarith
  have h116 := S.row116_db hr0 hrr0 hr01
  have hcp := S.coupled_EY4_W1d hVlo hVhi hcoup
  have hY2 : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.a
  have hrew : (fun z => S.d z * T r S.d z - ((1 - r₀ ^ 2) * (B_lo + B_hi) + r₀ ^ 2) * S.d z +
        α * (S.Y z ^ 4 - 3 * (V_lo + V_hi) * S.Y z ^ 2 + g_Bs * S.d z + g_Vs * S.Y z ^ 2)) =
      fun z => S.d z * T r S.d z +
        (-((1 - r₀ ^ 2) * (B_lo + B_hi) + r₀ ^ 2) + α * g_Bs) * S.d z +
        α * S.Y z ^ 4 + (α * (-3 * (V_lo + V_hi) + g_Vs)) * S.Y z ^ 2 := funext fun z => by ring
  rw [hrew, E_add, E_add, E_add, E_smul, E_smul, E_smul, hY2]
  have hαm : α * m_s = r₀ - r₀ ^ 2 := div_mul_cancel₀ _ hm.ne'
  have hmul_cp := mul_le_mul_of_nonneg_left hcp hα_nn
  have hβ_mul : (1 - r₀ ^ 2) * S.β ^ 2 ≤ (1 - r₀ ^ 2) * ((B_lo + B_hi) * S.β - B_lo * B_hi) :=
    mul_le_mul_of_nonneg_left hβ2 h1r2
  have hmul_cp' : (r₀ - r₀ ^ 2) * S.W1d + α * (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
      α * g_Bs * (S.β - B_lo) + α * g_Vs * (S.v - V_lo) ≤ α * (B_s - 3 * V_lo * V_hi) := by
    have hrew_cp : α * (m_s * S.W1d + (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
        g_Bs * (S.β - B_lo) + g_Vs * (S.v - V_lo)) =
        (α * m_s) * S.W1d + α * (E (fun z => S.Y z ^ 4) - 3 * (V_lo + V_hi) * S.v) +
        α * g_Bs * (S.β - B_lo) + α * g_Vs * (S.v - V_lo) := by ring
    rw [hrew_cp, hαm] at hmul_cp
    exact hmul_cp
  change E (fun z => S.d z * T r S.d z) +
      (-((1 - r₀ ^ 2) * (B_lo + B_hi) + r₀ ^ 2) + α * g_Bs) * S.β +
      α * E (fun z => S.Y z ^ 4) + α * (-3 * (V_lo + V_hi) + g_Vs) * S.v ≤ _
  linarith

end FourierSection

end YuQ9.Fourier


