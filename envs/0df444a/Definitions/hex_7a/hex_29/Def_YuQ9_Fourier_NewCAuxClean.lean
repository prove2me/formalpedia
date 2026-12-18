-- Prove2me | Definitions.hex_7a.hex_29.Def_YuQ9_Fourier_NewCAuxClean
-- name    : YuQ9_Fourier_NewCAuxClean
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:58:23.720089+00:00
-- url     : https://prove2.me/theorems/7a29059a-f0b2-5fc3-b123-ae13aec63524
-- title:
--   Upstream lift: YuQ9.Fourier.NewCAux
-- statement:
--   Verbatim lift of the upstream file YuQ9.Fourier.NewCAux from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Boxcar-averaged threshold potential `ψ_{a,b}(w) = (1 / (b - a)) ∫_a^b (|w| - m)_+ dm`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_3f.hex_f9.Def_Def_QStab_Cert_BB
import Definitions.hex_89.hex_ea.Def_QStab_Cert_NatRatCore
import Definitions.hex_82.hex_26.Def_QStab_Cert_Pair_JetSound
import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_51.hex_f2.Def_QStab_Stage2_Cont_Cert_CheckerSound
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_98.hex_2e.Def_YuQ9_Fourier_Khintchine
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Fourier.NewCAux`: Refinement 3 (`NEW_c` Boxcar-Averaged Neyman–Pearson)

Formalizes Refinement (3) of Subsection 4.2 (`verify_direct_c_witness_arb`,
`certify_direct_c_tilted_arb`) of `refs/yu_q9_end_to_end_proof.tex`:

1. Boxcar-averaged threshold potential `ψ_{a,b}(w) := (1 / (b - a)) ∫_a^b (|w| - m)_+ dm`
   and ternary Neyman–Pearson `c w ≤ ((a + b) / 2) |c| + ψ_{a,b}(w)`.
2. Gaussian smoothing `ψ_{a,b}(w) ≤ E_Z[ψ_{a,b}(w + s Z)]` and closed-form Gaussian baseline
   `E_Z[ψ_{a,b}(σ Z)] = (G̃(σ, b) - G̃(σ, a)) / (b - a)` where
   `G̃(σ, m) = σ m φ(m / σ) - (m² + σ²) Φ(-m / σ)`.
3. Exact Fourier identity with kernel `K_{a,b}(t) = cos(μ t) sinc(h t) / t²`
   (`μ = (a + b) / 2`, `h = (b - a) / 2`), and sharp kernel bound
   `|K_{a,b}(t)| ≤ min(t⁻², 2 / ((b - a) t³))`.
4. Tail bounds `I_exp_tot_ab_le` and `I_cos_cubic_div_pow_four_mono` (monotone for ALL `u > 0`!).
5. Witness-driven `direct_c_S4_lower_bound` and `direct_c_box_exclude`.
-/

namespace YuQ9.Fourier

open MeasureTheory Set Filter Finset QStab QStab.HC YuHalf.Cert
open scoped Topology

/-! ## 1. Boxcar Potential `ψ_{a,b}`, Ternary NP, and Gaussian Smoothing -/

/-- Boxcar-averaged threshold potential `ψ_{a,b}(w) = (1 / (b - a)) ∫_a^b (|w| - m)_+ dm`. -/
noncomputable def psi_ab (a b w : ℝ) : ℝ :=
  (1 / (b - a)) * ∫ m in a..b, posPart (|w| - m)

/-- Closed-form antiderivative `G̃(σ, m) = σ m φ(m / σ) - (m² + σ²) Φ(-m / σ)` of
`m ↦ E_Z[(|σ Z| - m)_+]`. -/
noncomputable def G_tilde (σ m : ℝ) : ℝ :=
  σ * m * stdNormalPdf (m / σ) - (m ^ 2 + σ ^ 2) * PhiNegReal (m / σ)

/-- Unnormalized sinc function `sinc(z) = sin(z) / z` with `sinc(0) = 1`. -/
noncomputable def sincReal (z : ℝ) : ℝ :=
  if z = 0 then 1 else Real.sin z / z

/-- Boxcar Fourier kernel `K_{a,b}(t) = cos(((a+b)/2) t) sinc(((b-a)/2) t) / t²`. -/
noncomputable def K_ab (a b t : ℝ) : ℝ :=
  Real.cos (((a + b) / 2) * t) * sincReal (((b - a) / 2) * t) / t ^ 2

/-- Cubic cosine-tail integral `I_cos_cubic(u; s, width)` arising from
`|K_{a,b}(t)| ≤ 2 / ((b - a) t³)`. -/
noncomputable def I_cos_cubic (u s width : ℝ) : ℝ :=
  (4 / (Real.pi * width)) * u ^ 2 *
    ∫ t in Ioi (Real.pi / (2 * |u|)),
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 3)

lemma psi_ab_nonneg {a b : ℝ} (hab : a < b) (w : ℝ) : 0 ≤ psi_ab a b w := by
  unfold psi_ab
  refine mul_nonneg (by positivity) ?_
  rw [intervalIntegral.integral_of_le hab.le]
  exact setIntegral_nonneg measurableSet_Ioc fun m _ => le_max_right _ _

/-- **Ternary Neyman–Pearson for `ψ_{a,b}`:** for `c ∈ {-1, 0, +1}` and `a < b`:
`c w ≤ ((a + b) / 2) |c| + ψ_{a,b}(w)`. -/
theorem ternary_NP_psi_ab {c a b : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) (hab : a < b) (w : ℝ) :
    c * w ≤ ((a + b) / 2) * |c| + psi_ab a b w := by
  have hpt : ∀ m : ℝ, c * w ≤ m * |c| + posPart (|w| - m) := fun m => by
    unfold posPart
    have hc1 : |c| ≤ 1 := by rcases hc with rfl | rfl | rfl <;> norm_num
    have hcw : c * w ≤ |c| * |w| := by
      calc c * w ≤ |c * w| := le_abs_self _
        _ = |c| * |w| := abs_mul c w
    have hdiff : |c| * (|w| - m) ≤ max (|w| - m) 0 := by
      rcases le_or_gt (|w| - m) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg c) h).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left h.le hc1).trans (le_max_left _ _)
    linarith
  have hcont : Continuous (fun m : ℝ => m * |c| + posPart (|w| - m)) := by
    unfold posPart; fun_prop
  have hint_rhs : IntervalIntegrable (fun m : ℝ => m * |c| + posPart (|w| - m)) volume a b :=
    hcont.intervalIntegrable a b
  have hint_lhs : IntervalIntegrable (fun _ : ℝ => c * w) volume a b := intervalIntegrable_const
  have hint_mono : ∫ m in a..b, c * w ≤ ∫ m in a..b, (m * |c| + posPart (|w| - m)) :=
    intervalIntegral.integral_mono_on hab.le hint_lhs hint_rhs fun m _ => hpt m
  have hlhs : ∫ _m in a..b, c * w = (b - a) * (c * w) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hrhs : ∫ m in a..b, (m * |c| + posPart (|w| - m)) =
      (b - a) * (((a + b) / 2) * |c|) + ∫ m in a..b, posPart (|w| - m) := by
    have h1 : IntervalIntegrable (fun m : ℝ => m * |c|) volume a b :=
      (Continuous.intervalIntegrable (by fun_prop) a b)
    have h2 : IntervalIntegrable (fun m : ℝ => posPart (|w| - m)) volume a b := by
      unfold posPart; exact Continuous.intervalIntegrable (by fun_prop) a b
    rw [intervalIntegral.integral_add h1 h2]
    congr 1
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [hlhs, hrhs] at hint_mono
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_pos.mpr hba).le
  unfold psi_ab
  have hL : (b - a)⁻¹ * ((b - a) * (c * w)) = c * w := by field_simp [hba.ne']
  have hR : (b - a)⁻¹ * ((b - a) * (((a + b) / 2) * |c|) + ∫ m in a..b, posPart (|w| - m)) =
      ((a + b) / 2) * |c| + 1 / (b - a) * ∫ m in a..b, posPart (|w| - m) := by
    field_simp [hba.ne']
  linarith

/-- Fubini swap: for `0 ≤ a < b`, `s > 0`, and any `w : ℝ`:
`E_Z[ψ_{a,b}(w + s Z)] = (1 / (b - a)) ∫_a^b symPosPartGauss m s w dm`. -/
theorem gaussExpect_psi_ab_eq_avg {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : 0 < s) (w : ℝ) :
    gaussExpect (fun z => psi_ab a b (w + s * z)) =
      (1 / (b - a)) * ∫ m in a..b, symPosPartGauss m s w := by
  have hba : 0 < b - a := sub_pos.mpr hab
  unfold gaussExpect psi_ab
  simp_rw [intervalIntegral.integral_of_le hab.le]
  have hpull1 : (fun z : ℝ => (1 / (b - a) * ∫ m in Ioc a b, posPart (|w + s * z| - m)) * stdNormalPdf z) =
      fun z => (1 / (b - a)) * ∫ m in Ioc a b, posPart (|w + s * z| - m) * stdNormalPdf z := by
    funext z; rw [integral_mul_const]; ring
  rw [hpull1, integral_const_mul]
  congr 1
  -- Fubini on `volume.prod (volume.restrict (Ioc a b))`:
  let F : ℝ × ℝ → ℝ := fun p => posPart (|w + s * p.1| - p.2) * stdNormalPdf p.1
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioc a b))) := by
    have hdom_z : Integrable (fun z : ℝ => (|w| + s * (1 + z ^ 2)) * stdNormalPdf z) volume := by
      have h1 := integrable_stdNormalPdf.const_mul (|w| + s)
      have h2 := (integrable_pow_mul_stdNormalPdf 2).const_mul s
      exact (h1.add h2).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
    have hdom_m : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc a b)) :=
      integrableOn_const (by simp)
    have hdom := Integrable.mul_prod hdom_z hdom_m
    have hmeas : AEStronglyMeasurable F (volume.prod (volume.restrict (Ioc a b))) := by
      have hc : Continuous F := by unfold F posPart; fun_prop
      exact hc.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ (p : ℝ × ℝ) ∂(volume.prod (volume.restrict (Ioc a b))), p.2 ∈ Ioc a b :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).mpr
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    have hm_nn : 0 ≤ p.2 := ha.trans hp.1.le
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_pos (stdNormalPdf_pos _), mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (stdNormalPdf_nonneg _)
    unfold posPart
    have hz_le : |p.1| ≤ 1 + p.1 ^ 2 := by
      rcases le_or_gt |p.1| 1 with h | h
      · linarith [sq_nonneg p.1]
      · rw [← sq_abs]; nlinarith [abs_nonneg p.1]
    have habs : |w + s * p.1| ≤ |w| + s * (1 + p.1 ^ 2) := by
      calc |w + s * p.1| ≤ |w| + |s * p.1| := abs_add_le _ _
        _ = |w| + s * |p.1| := by rw [abs_mul, abs_of_pos hs]
        _ ≤ |w| + s * (1 + p.1 ^ 2) := by nlinarith
    exact max_le (by linarith) (by positivity)
  rw [MeasureTheory.integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun m hm => ?_
  have hm_nn : 0 ≤ m := ha.trans hm.1.le
  exact (symPosPartGauss_eq_expect_abs_sub hm_nn s w).symm

/-- Gaussian smoothing Jensen inequality for `ψ_{a,b}`:
for `0 ≤ a < b` and `s > 0`, `ψ_{a,b}(w) ≤ E_Z[ψ_{a,b}(w + s Z)]`. -/
theorem psi_ab_le_gaussExpect {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : 0 < s) (w : ℝ) :
    psi_ab a b w ≤ gaussExpect (fun z => psi_ab a b (w + s * z)) := by
  rw [gaussExpect_psi_ab_eq_avg ha hab hs w]
  unfold psi_ab
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  have hint_lhs : IntegrableOn (fun m : ℝ => posPart (|w| - m)) (Ioc a b) volume := by
    unfold posPart; exact (Continuous.intervalIntegrable (by fun_prop) a b).1
  have hint_rhs : IntegrableOn (fun m : ℝ => symPosPartGauss m s w) (Ioc a b) volume := by
    have hcont : Continuous (fun m : ℝ => symPosPartGauss m s w) := by
      have heq : (fun m : ℝ => symPosPartGauss m s w) = fun m =>
          (w - m) * PhiReal ((w - m) / s) + s * stdNormalPdf ((w - m) / s) +
          ((-w - m) * PhiReal ((-w - m) / s) + s * stdNormalPdf ((-w - m) / s)) :=
        funext fun m => symPosPartGauss_eq m hs w
      rw [heq]
      have hPhi : Continuous PhiReal :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_PhiReal x).continuousAt
      have hpdf : Continuous stdNormalPdf := continuous_stdNormalPdf
      fun_prop
    exact (hcont.intervalIntegrable a b).1
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun m hm => ?_
  have hm_nn : 0 ≤ m := ha.trans hm.1.le
  rw [symPosPartGauss_eq_expect_abs_sub hm_nn s w]
  rcases le_or_gt |w| m with h | h
  · have h0 : posPart (|w| - m) = 0 := max_eq_right (by linarith)
    rw [h0]; unfold gaussExpect
    exact integral_nonneg fun z => mul_nonneg (le_max_right _ _) (stdNormalPdf_nonneg z)
  · have hpos : posPart (|w| - m) = |w| - m := max_eq_left (by linarith)
    rw [hpos]
    have h1 : |w| ≤ gaussExpect (fun z => |w + s * z|) := abs_le_gaussExpect_add w s
    have hint_abs : Integrable (fun z : ℝ => |w + s * z| * stdNormalPdf z) := by
      have hdom : Integrable (fun z : ℝ => (|w| + s * (1 + z ^ 2)) * stdNormalPdf z) := by
        have h1' := integrable_stdNormalPdf.const_mul (|w| + s)
        have h2' := (integrable_pow_mul_stdNormalPdf 2).const_mul s
        exact (h1'.add h2').congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (stdNormalPdf_pos z)]
      refine mul_le_mul_of_nonneg_right ?_ (stdNormalPdf_nonneg z)
      have hz_le : |z| ≤ 1 + z ^ 2 := by
        rcases le_or_gt |z| 1 with hz | hz
        · linarith [sq_nonneg z]
        · rw [← sq_abs]; nlinarith [abs_nonneg z]
      calc |w + s * z| ≤ |w| + |s * z| := abs_add_le _ _
        _ = |w| + s * |z| := by rw [abs_mul, abs_of_pos hs]
        _ ≤ |w| + s * (1 + z ^ 2) := by nlinarith
    have hint_p : Integrable (fun z : ℝ => posPart (|w + s * z| - m) * stdNormalPdf z) := by
      refine hint_abs.mono' (Continuous.aestronglyMeasurable (by unfold posPart; fun_prop))
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_pos (stdNormalPdf_pos z)]
      refine mul_le_mul_of_nonneg_right ?_ (stdNormalPdf_nonneg z)
      exact max_le (by linarith) (abs_nonneg _)
    have h2 : gaussExpect (fun z => |w + s * z|) - m ≤
        gaussExpect (fun z => posPart (|w + s * z| - m)) := by
      have hsub : gaussExpect (fun z => |w + s * z|) - m =
          ∫ z : ℝ, (|w + s * z| - m) * stdNormalPdf z := by
        unfold gaussExpect
        have hrew : (fun z : ℝ => (|w + s * z| - m) * stdNormalPdf z) =
            fun z => |w + s * z| * stdNormalPdf z - m * stdNormalPdf z := funext fun z => by ring
        rw [hrew, integral_sub hint_abs (integrable_stdNormalPdf.const_mul m),
          integral_const_mul, integral_stdNormalPdf, mul_one]
      rw [hsub]; unfold gaussExpect
      refine integral_mono (by
        have hrew : (fun z : ℝ => (|w + s * z| - m) * stdNormalPdf z) =
            fun z => |w + s * z| * stdNormalPdf z - m * stdNormalPdf z := funext fun z => by ring
        rw [hrew]; exact hint_abs.sub (integrable_stdNormalPdf.const_mul m)) hint_p fun z =>
          mul_le_mul_of_nonneg_right (le_max_left _ _) (stdNormalPdf_nonneg z)
    linarith

/-! ## 2. Exact Closed Form of `E_Z[ψ_{a,b}(σ Z)]` via `G̃(σ, m)` -/

lemma hasDerivAt_G_tilde {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    HasDerivAt (G_tilde σ) (symPosPartGauss m σ 0) m := by
  have hdiv : HasDerivAt (fun x : ℝ => x / σ) (1 / σ) m := by
    have := (hasDerivAt_id m).div_const σ
    exact this.congr_deriv (by ring)
  have hpdf : HasDerivAt (fun x : ℝ => stdNormalPdf (x / σ))
      ((-(m / σ) * stdNormalPdf (m / σ)) * (1 / σ)) m := by
    change HasDerivAt (stdNormalPdf ∘ fun x => x / σ) _ m
    exact (hasDerivAt_stdNormalPdf (m / σ)).comp m hdiv
  have ht1 : HasDerivAt (fun x : ℝ => σ * x * stdNormalPdf (x / σ))
      (σ * stdNormalPdf (m / σ) + σ * m * ((-(m / σ) * stdNormalPdf (m / σ)) * (1 / σ))) m := by
    have hlin : HasDerivAt (fun x : ℝ => σ * x) σ m := by
      simpa using (hasDerivAt_id m).const_mul σ
    exact hlin.mul hpdf
  have hphi : HasDerivAt (fun x : ℝ => PhiNegReal (x / σ)) (-stdNormalPdf (m / σ) * (1 / σ)) m := by
    change HasDerivAt (PhiNegReal ∘ fun x => x / σ) _ m
    exact (hasDerivAt_PhiNegReal (m / σ)).comp m hdiv
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 + σ ^ 2) (2 * m) m := by
    simpa using (hasDerivAt_pow 2 m).add_const (σ ^ 2)
  have ht2 : HasDerivAt (fun x : ℝ => (x ^ 2 + σ ^ 2) * PhiNegReal (x / σ))
      (2 * m * PhiNegReal (m / σ) + (m ^ 2 + σ ^ 2) * (-stdNormalPdf (m / σ) * (1 / σ))) m :=
    hq.mul hphi
  refine ((ht1.sub ht2).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)).congr_deriv ?_
  rw [symPosPartGauss_at_zero m hσ]
  field_simp [hσ.ne']; ring

/-- Exact closed form of the Gaussian baseline `E_Z[ψ_{a,b}(σ Z)]` (Section 4.2, eq. (1778)). -/
theorem gaussExpect_psi_ab_gauss {a b σ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hσ : 0 < σ) :
    gaussExpect (fun z => psi_ab a b (σ * z)) = (G_tilde σ b - G_tilde σ a) / (b - a) := by
  have h0 := gaussExpect_psi_ab_eq_avg ha hab hσ 0
  simp only [zero_add] at h0
  rw [h0]
  have hcont : Continuous (fun m : ℝ => symPosPartGauss m σ 0) := by
    have heq : (fun m : ℝ => symPosPartGauss m σ 0) =
        fun m => 2 * (σ * stdNormalPdf (m / σ) - m * PhiNegReal (m / σ)) :=
      funext fun m => symPosPartGauss_at_zero m hσ
    rw [heq]
    have hPhi : Continuous PhiNegReal :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_PhiNegReal x).continuousAt
    have hpdf : Continuous stdNormalPdf := continuous_stdNormalPdf
    fun_prop
  have hftc : ∫ m in a..b, symPosPartGauss m σ 0 = G_tilde σ b - G_tilde σ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun m _ => hasDerivAt_G_tilde hσ m) (hcont.intervalIntegrable a b)
  rw [hftc]; ring

/-! ## 3. Kernel `K_{a,b}` Properties and Exact Fourier Representation -/

lemma abs_sincReal_le_one (z : ℝ) : |sincReal z| ≤ 1 := by
  unfold sincReal
  split_ifs with hz
  · norm_num
  · rw [abs_div, div_le_one (abs_pos.mpr hz)]
    exact Real.abs_sin_le_abs

lemma abs_K_ab_le {a b t : ℝ} (hab : a < b) (ht : 0 < t) :
    |K_ab a b t| ≤ min (1 / t ^ 2) (2 / ((b - a) * t ^ 3)) := by
  unfold K_ab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hht : 0 < ((b - a) / 2) * t := by positivity
  rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos ht)]
  refine le_min ?_ ?_
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (abs_sincReal_le_one _)
  · have hsinc : |sincReal (((b - a) / 2) * t)| ≤ 2 / ((b - a) * t) := by
      unfold sincReal
      rw [if_neg hht.ne', abs_div, abs_of_pos hht]
      calc |Real.sin (((b - a) / 2) * t)| / (((b - a) / 2) * t)
          ≤ 1 / (((b - a) / 2) * t) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hht.le
        _ = 2 / ((b - a) * t) := by field_simp [hba.ne', ht.ne']
    calc |Real.cos (((a + b) / 2) * t)| * |sincReal (((b - a) / 2) * t)| / t ^ 2
        ≤ 1 * (2 / ((b - a) * t)) / t ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
          exact mul_le_mul (Real.abs_cos_le_one _) hsinc (abs_nonneg _) zero_le_one
      _ = 2 / ((b - a) * t ^ 3) := by field_simp [hba.ne', ht.ne']

lemma integral_Ioc_cos_mul_eq {a b t : ℝ} (hab : a < b) (ht : 0 < t) :
    ∫ m in Ioc a b, Real.cos (m * t) =
      (b - a) * Real.cos (((a + b) / 2) * t) * sincReal (((b - a) / 2) * t) := by
  rw [← intervalIntegral.integral_of_le hab.le]
  have hd : ∀ m ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => Real.sin (x * t) / t) (Real.cos (m * t)) m := by
    intro m _
    have h1 : HasDerivAt (fun x : ℝ => x * t) t m := by simpa using (hasDerivAt_id m).mul_const t
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (x * t)) (Real.cos (m * t) * t) m := by
      change HasDerivAt (Real.sin ∘ fun x => x * t) _ m
      exact (Real.hasDerivAt_sin (m * t)).comp m h1
    refine (h2.div_const t).congr_deriv ?_
    field_simp [ht.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) a b)]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hht : ((b - a) / 2) * t ≠ 0 := by positivity
  unfold sincReal
  rw [if_neg hht]
  have hsub : Real.sin (b * t) - Real.sin (a * t) =
      2 * Real.sin (((b - a) / 2) * t) * Real.cos (((a + b) / 2) * t) := by
    have h := Real.sin_sub_sin (b * t) (a * t)
    have h1 : (b * t - a * t) / 2 = ((b - a) / 2) * t := by ring
    have h2 : (b * t + a * t) / 2 = ((a + b) / 2) * t := by ring
    rw [h1, h2] at h; linarith
  rw [← sub_div, hsub]
  field_simp [ht.ne', hba.ne']

/-- **Exact `NEW_c` Fourier Identity:** for `0 ≤ a < b`, `s > 0`, and any `u : ι → ℝ`:
`E[ψ_{a,b}(W + s Z)] - E[ψ_{a,b}(√(1 + s²) Z)] = (2/π) ∫_{t>0} K_{a,b}(t) e^{-s² t²/2} (e^{-t²/2} - ∏ cos(uⱼ t)) dt`. -/
theorem E_psi_ab_gauss_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : 0 < s) :
    E (fun x => gaussExpect (fun z => psi_ab a b (radSum u x + s * z))) -
      (G_tilde (Real.sqrt (1 + s ^ 2)) b - G_tilde (Real.sqrt (1 + s ^ 2)) a) / (b - a) =
      (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        K_ab a b t * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hσ : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hG := gaussExpect_psi_ab_gauss ha hab hσ
  have hG' : (G_tilde (Real.sqrt (1 + s ^ 2)) b - G_tilde (Real.sqrt (1 + s ^ 2)) a) / (b - a) =
      (1 / (b - a)) * ∫ m in a..b, symPosPartGauss m (Real.sqrt (1 + s ^ 2)) 0 := by
    have h0 := gaussExpect_psi_ab_eq_avg ha hab hσ 0
    simp only [zero_add] at h0
    linarith
  have hE_eq : E (fun x => gaussExpect (fun z => psi_ab a b (radSum u x + s * z))) =
      (1 / (b - a)) * ∫ m in a..b, E (fun x => symPosPartGauss m s (radSum u x)) := by
    have hpt : (fun x => gaussExpect (fun z => psi_ab a b (radSum u x + s * z))) =
        fun x => (1 / (b - a)) * ∫ m in a..b, symPosPartGauss m s (radSum u x) :=
      funext fun x => gaussExpect_psi_ab_eq_avg ha hab hs (radSum u x)
    rw [hpt, E_smul]
    congr 1
    unfold E
    have hcont_x : ∀ x : ι → Bool, Continuous (fun m : ℝ => symPosPartGauss m s (radSum u x)) := by
      intro x
      have heq : (fun m : ℝ => symPosPartGauss m s (radSum u x)) = fun m =>
          (radSum u x - m) * PhiReal ((radSum u x - m) / s) + s * stdNormalPdf ((radSum u x - m) / s) +
          ((-radSum u x - m) * PhiReal ((-radSum u x - m) / s) + s * stdNormalPdf ((-radSum u x - m) / s)) :=
        funext fun m => symPosPartGauss_eq m hs (radSum u x)
      rw [heq]
      have hPhi : Continuous PhiReal :=
        continuous_iff_continuousAt.mpr fun z => (hasDerivAt_PhiReal z).continuousAt
      have hpdf : Continuous stdNormalPdf := continuous_stdNormalPdf
      fun_prop
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum fun x _ => (hcont_x x).intervalIntegrable a b]
  have hsub_int : E (fun x => gaussExpect (fun z => psi_ab a b (radSum u x + s * z))) -
      (G_tilde (Real.sqrt (1 + s ^ 2)) b - G_tilde (Real.sqrt (1 + s ^ 2)) a) / (b - a) =
      (1 / (b - a)) * ∫ m in Ioc a b,
        (E (fun x => symPosPartGauss m s (radSum u x)) - symPosPartGauss m (Real.sqrt (1 + s ^ 2)) 0) := by
    rw [hE_eq, hG', ← mul_sub]
    congr 1
    have hcont1 : IntervalIntegrable (fun m : ℝ => E (fun x => symPosPartGauss m s (radSum u x))) volume a b := by
      unfold E
      refine IntervalIntegrable.div_const ?_ _
      refine Continuous.intervalIntegrable (continuous_finsetSum Finset.univ fun x _ => ?_) a b
      have heq : (fun m : ℝ => symPosPartGauss m s (radSum u x)) = fun m =>
          (radSum u x - m) * PhiReal ((radSum u x - m) / s) + s * stdNormalPdf ((radSum u x - m) / s) +
          ((-radSum u x - m) * PhiReal ((-radSum u x - m) / s) + s * stdNormalPdf ((-radSum u x - m) / s)) :=
        funext fun m => symPosPartGauss_eq m hs (radSum u x)
      rw [heq]
      have hPhi : Continuous PhiReal :=
        continuous_iff_continuousAt.mpr fun z => (hasDerivAt_PhiReal z).continuousAt
      have hpdf : Continuous stdNormalPdf := continuous_stdNormalPdf
      fun_prop
    have hcont2 : IntervalIntegrable (fun m : ℝ => symPosPartGauss m (Real.sqrt (1 + s ^ 2)) 0) volume a b := by
      have heq : (fun m : ℝ => symPosPartGauss m (Real.sqrt (1 + s ^ 2)) 0) =
          fun m => 2 * (Real.sqrt (1 + s ^ 2) * stdNormalPdf (m / Real.sqrt (1 + s ^ 2)) -
            m * PhiNegReal (m / Real.sqrt (1 + s ^ 2))) :=
        funext fun m => symPosPartGauss_at_zero m hσ
      rw [heq]
      have hPhi : Continuous PhiNegReal :=
        continuous_iff_continuousAt.mpr fun z => (hasDerivAt_PhiNegReal z).continuousAt
      have hpdf : Continuous stdNormalPdf := continuous_stdNormalPdf
      exact Continuous.intervalIntegrable (by fun_prop) a b
    rw [← intervalIntegral.integral_sub hcont1 hcont2, intervalIntegral.integral_of_le hab.le]
  rw [hsub_int]
  simp_rw [E_symPosPartGauss_sub_gauss u _ hs, integral_const_mul]
  -- Fubini on `(volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))`:
  let G : ℝ × ℝ → ℝ := fun p =>
    (Real.cos (p.1 * p.2) * Real.exp (-(s ^ 2 * p.2 ^ 2) / 2) / p.2 ^ 2) *
      (Real.exp (-(p.2 ^ 2) / 2) - ∏ j, Real.cos (u j * p.2))
  have hdom_t : IntegrableOn (fun t : ℝ =>
      (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) *
        ((1 - Real.exp (-(t ^ 2) / 2)) + (1 - ∏ j, Real.cos (u j * t))))
      (Ioi (0 : ℝ)) volume := by
    have hprod : IntegrableOn (fun t : ℝ =>
        ((1 - ∏ j, Real.cos (u j * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2))
        (Ioi (0 : ℝ)) volume := by
      have hsum : IntegrableOn (fun t : ℝ =>
          (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (0 * t) *
            Real.exp (-(s ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι) (Ioi (0 : ℝ)) volume :=
        (integrable_finsetSum Finset.univ fun x _ =>
          integrableOn_one_sub_cos_div_sq_mul_exp 0 hs (radSum u x)).div_const _
      refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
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
      have hcomm : ∏ j, Real.cos (t * u j) = ∏ j, Real.cos (u j * t) :=
        Finset.prod_congr rfl fun j _ => by rw [mul_comm]
      rw [hcomm]; ring
    have hexp : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2))
        (Ioi (0 : ℝ)) volume := by
      have hb : 0 < s ^ 2 / 2 := by positivity
      have hd : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(s ^ 2 * t ^ 2) / 2))
          (Ioi (0 : ℝ)) volume :=
        (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by
          dsimp only; rw [show -(s ^ 2 / 2) * t ^ 2 = -(s ^ 2 * t ^ 2) / 2 by ring])).const_mul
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
    have hsum_pe : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2) +
        ((1 - ∏ j, Real.cos (u j * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume :=
      hexp.add hprod
    exact hsum_pe.congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hG_int : Integrable G ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom_m : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc a b)) :=
      integrableOn_const (by simp)
    have hdom := Integrable.mul_prod hdom_m hdom_t
    have hmeas : AEStronglyMeasurable G ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm : Measurable G := by unfold G; fun_prop
      exact hm.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ (p : ℝ × ℝ) ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi (0 : ℝ)))),
        0 < p.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).mpr
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with p hp
    dsimp only [G]
    rw [one_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      show |p.2 ^ 2| = p.2 ^ 2 from abs_of_pos (sq_pos_of_pos hp)]
    have hdiff : |Real.exp (-(p.2 ^ 2) / 2) - ∏ j, Real.cos (u j * p.2)| ≤
        (1 - Real.exp (-(p.2 ^ 2) / 2)) + (1 - ∏ j, Real.cos (u j * p.2)) := by
      have h1 : Real.exp (-(p.2 ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg p.2])
      have h2 : ∏ j, Real.cos (u j * p.2) ≤ 1 := by
        calc ∏ j, Real.cos (u j * p.2) ≤ |∏ j, Real.cos (u j * p.2)| := le_abs_self _
          _ = ∏ j, |Real.cos (u j * p.2)| := Finset.abs_prod _ _
          _ ≤ ∏ _j : ι, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
          _ = 1 := Finset.prod_const_one
      have heq : Real.exp (-(p.2 ^ 2) / 2) - ∏ j, Real.cos (u j * p.2) =
          (1 - ∏ j, Real.cos (u j * p.2)) - (1 - Real.exp (-(p.2 ^ 2) / 2)) := by ring
      rw [heq]
      calc |(1 - ∏ j, Real.cos (u j * p.2)) - (1 - Real.exp (-(p.2 ^ 2) / 2))|
          ≤ |1 - ∏ j, Real.cos (u j * p.2)| + |1 - Real.exp (-(p.2 ^ 2) / 2)| := abs_sub _ _
        _ = (1 - ∏ j, Real.cos (u j * p.2)) + (1 - Real.exp (-(p.2 ^ 2) / 2)) := by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        _ = (1 - Real.exp (-(p.2 ^ 2) / 2)) + (1 - ∏ j, Real.cos (u j * p.2)) := by ring
    calc |Real.cos (p.1 * p.2)| * Real.exp (-(s ^ 2 * p.2 ^ 2) / 2) / p.2 ^ 2 *
          |Real.exp (-(p.2 ^ 2) / 2) - ∏ j, Real.cos (u j * p.2)|
        ≤ 1 * Real.exp (-(s ^ 2 * p.2 ^ 2) / 2) / p.2 ^ 2 *
          ((1 - Real.exp (-(p.2 ^ 2) / 2)) + (1 - ∏ j, Real.cos (u j * p.2))) := by
            refine mul_le_mul ?_ hdiff (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le) (sq_nonneg _)
      _ = Real.exp (-(s ^ 2 * p.2 ^ 2) / 2) / p.2 ^ 2 *
          ((1 - Real.exp (-(p.2 ^ 2) / 2)) + (1 - ∏ j, Real.cos (u j * p.2))) := by ring
  rw [MeasureTheory.integral_integral_swap hG_int, ← mul_assoc, mul_comm (1 / (b - a)), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hpull : ∫ m in Ioc a b,
      (Real.cos (m * t) * Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) *
        (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)) =
      (∫ m in Ioc a b, Real.cos (m * t)) *
        ((Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))) := by
    rw [← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioc fun m _ => by ring
  have htpos : 0 < t := ht
  rw [hpull, integral_Ioc_cos_mul_eq hab htpos]
  unfold K_ab
  field_simp [hba.ne', htpos.ne']

/-! ## 4. Tail Bounds `I_exp_tot_ab` and `I_cos_cubic` -/

lemma integrableOn_abs_K_ab_mul_exp {a b T α : ℝ} (hab : a < b) (hT : 0 < T) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2)) (Ioi T) volume := by
  have hdom := integrableOn_exp_div_sq hT hα
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2))
      (volume.restrict (Ioi T)) := by
    have hcont : ContinuousOn (fun t : ℝ => |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2)) (Ioi T) := by
      have hK_eq : EqOn (fun t => K_ab a b t)
          (fun t => Real.cos (((a + b) / 2) * t) * (Real.sin (((b - a) / 2) * t) / (((b - a) / 2) * t)) / t ^ 2)
          (Ioi T) := fun t ht => by
        have ht0 : 0 < t := hT.trans ht
        have hba : 0 < b - a := sub_pos.mpr hab
        dsimp only; unfold K_ab sincReal
        rw [if_neg (by positivity)]
      have hK_cont : ContinuousOn (K_ab a b) (Ioi T) := by
        refine ContinuousOn.congr ?_ hK_eq
        refine ContinuousOn.div ?_ (Continuous.continuousOn (by fun_prop))
          (fun t ht => (sq_pos_of_pos (hT.trans ht)).ne')
        refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
        exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
          (Continuous.continuousOn (by fun_prop)) (fun t ht => by
            have ht0 : 0 < t := hT.trans ht
            have hba : 0 < b - a := sub_pos.mpr hab
            positivity)
      exact (ContinuousOn.abs hK_cont).mul (Continuous.continuousOn (by fun_prop))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := hT.trans ht
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
  calc |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2)
      ≤ (1 / t ^ 2) * Real.exp (-(α * t ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right ((abs_K_ab_le hab ht0).trans (min_le_left _ _)) (Real.exp_pos _).le
    _ = Real.exp (-(α * t ^ 2) / 2) / t ^ 2 := by ring

/-- Exact exponential tail bound (`_I_exp_tot_ab_arb`, line 832):
`(4/π) ∫_T^∞ |K_{a,b}(t)| e^{-α t²/2} dt ≤ min(2 I_exp(T, α), (8 / (π (b - a))) e^{-α T²/2} min(1/(α T⁴), 1/(2 T²)))`. -/
theorem I_exp_tot_ab_le {a b T α : ℝ} (hab : a < b) (hT : 0 < T) (hα : 0 < α) :
    (4 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2) ≤
      min (2 * I_exp T α)
        ((8 / (Real.pi * (b - a))) * Real.exp (-(α * T ^ 2) / 2) *
          min (1 / (α * T ^ 4)) (1 / (2 * T ^ 2))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hintK := integrableOn_abs_K_ab_mul_exp hab hT hα
  refine le_min ?_ ?_
  · -- Bound 1: `|K_{a,b}(t)| ≤ 1 / t²`:
    unfold I_exp
    have hle : ∫ t in Ioi T, |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2) ≤
        ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 := by
      refine setIntegral_mono_on hintK (integrableOn_exp_div_sq hT hα) measurableSet_Ioi fun t ht => ?_
      have h1 := (abs_K_ab_le hab (hT.trans ht)).trans (min_le_left _ _)
      calc |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2)
          ≤ (1 / t ^ 2) * Real.exp (-(α * t ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-(α * t ^ 2) / 2) / t ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
    refine hmul.trans_eq ?_; ring
  · -- Bound 2: `|K_{a,b}(t)| ≤ 2 / ((b - a) t³)`:
    have hint3 : IntegrableOn (fun t : ℝ => Real.exp (-(α * t ^ 2) / 2) / t ^ 3) (Ioi T) volume := by
      refine ((integrableOn_exp_div_sq hT hα).const_mul (1 / T)).mono' ?_ ?_
      · exact (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
          (Continuous.continuousOn (by fun_prop))
          (fun t ht => (pow_pos (hT.trans ht) 3).ne')).aestronglyMeasurable measurableSet_Ioi
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht_gt : T < t := ht
        have ht0 : 0 < t := hT.trans ht_gt
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos ht0 3))]
        have ht3 : 1 / t ^ 3 ≤ (1 / T) * (1 / t ^ 2) := by
          rw [show (1 / T) * (1 / t ^ 2) = 1 / (T * t ^ 2) by ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [ht_gt.le, sq_nonneg t])
        calc Real.exp (-(α * t ^ 2) / 2) / t ^ 3 = (1 / t ^ 3) * Real.exp (-(α * t ^ 2) / 2) := by ring
          _ ≤ ((1 / T) * (1 / t ^ 2)) * Real.exp (-(α * t ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right ht3 (Real.exp_pos _).le
          _ = 1 / T * (Real.exp (-(α * t ^ 2) / 2) / t ^ 2) := by ring
    have hstep1 : (4 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2) ≤
        (8 / (Real.pi * (b - a))) * ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 3 := by
      have hle : ∫ t in Ioi T, |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2) ≤
          ∫ t in Ioi T, (2 / (b - a)) * (Real.exp (-(α * t ^ 2) / 2) / t ^ 3) := by
        refine setIntegral_mono_on hintK (hint3.const_mul _) measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := hT.trans ht
        have h2 := (abs_K_ab_le hab ht0).trans (min_le_right _ _)
        calc |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2)
            ≤ (2 / ((b - a) * t ^ 3)) * Real.exp (-(α * t ^ 2) / 2) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (2 / (b - a)) * (Real.exp (-(α * t ^ 2) / 2) / t ^ 3) := by
              field_simp [hba.ne', ht0.ne']
      rw [integral_const_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
      refine hmul.trans_eq ?_; field_simp [Real.pi_pos.ne', hba.ne']; ring
    refine hstep1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    refine le_min ?_ ?_
    · -- `∫_T^∞ e^{-α t²/2} / t³ dt ≤ (1 / (α T⁴)) e^{-α T²/2}`:
      have hint_te : IntegrableOn (fun t : ℝ => t * Real.exp (-(α * t ^ 2) / 2)) (Ioi T) volume :=
        ((integrable_pow_mul_exp_neg_mul_sq 1 (b := α / 2) (by positivity)).congr
          (Eventually.of_forall fun t => by
            dsimp only; rw [pow_one, show -(α / 2) * t ^ 2 = -(α * t ^ 2) / 2 by ring])).integrableOn
      have hval : ∫ t in Ioi T, t * Real.exp (-(α * t ^ 2) / 2) = Real.exp (-(α * T ^ 2) / 2) / α := by
        have hd : ∀ t ∈ Ici T, HasDerivAt (fun x : ℝ => -Real.exp (-(α * x ^ 2) / 2) / α)
            (t * Real.exp (-(α * t ^ 2) / 2)) t := fun t _ => by
          have h1 : HasDerivAt (fun x : ℝ => -(α * x ^ 2) / 2) (-(α * t)) t := by
            have := ((hasDerivAt_pow 2 t).const_mul α).neg.div_const 2
            exact this.congr_deriv (by ring)
          have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(α * x ^ 2) / 2))
              (Real.exp (-(α * t ^ 2) / 2) * (-(α * t))) t := by
            change HasDerivAt (Real.exp ∘ fun x => -(α * x ^ 2) / 2) _ t
            exact (Real.hasDerivAt_exp _).comp t h1
          refine (h2.neg.div_const α).congr_deriv ?_
          field_simp [hα.ne']
        have htend : Tendsto (fun x : ℝ => -Real.exp (-(α * x ^ 2) / 2) / α) atTop (𝓝 0) := by
          have h0 := tendsto_pow_mul_exp_neg_mul_sq_atTop 0 (b := α / 2) (by positivity)
          have h1 : Tendsto (fun x : ℝ => Real.exp (-(α * x ^ 2) / 2)) atTop (𝓝 0) := by
            refine h0.congr fun x => ?_
            simp only [pow_zero, one_mul, show -(α / 2) * x ^ 2 = -(α * x ^ 2) / 2 by ring]
          simpa using (h1.neg.div_const α)
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_te htend
        rw [hftc]; ring
      calc ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 3
          ≤ ∫ t in Ioi T, (1 / T ^ 4) * (t * Real.exp (-(α * t ^ 2) / 2)) := by
            refine setIntegral_mono_on hint3 (hint_te.const_mul _) measurableSet_Ioi fun t ht => ?_
            have ht_gt : T < t := ht
            have ht0 : 0 < t := hT.trans ht_gt
            have hT4 : T ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hT.le ht_gt.le 4
            have hinv : 1 / t ^ 3 ≤ t / T ^ 4 := by
              rw [div_le_div_iff₀ (pow_pos ht0 3) (pow_pos hT 4)]
              nlinarith [show t * t ^ 3 = t ^ 4 by ring]
            calc Real.exp (-(α * t ^ 2) / 2) / t ^ 3 = (1 / t ^ 3) * Real.exp (-(α * t ^ 2) / 2) := by ring
              _ ≤ (t / T ^ 4) * Real.exp (-(α * t ^ 2) / 2) := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
              _ = 1 / T ^ 4 * (t * Real.exp (-(α * t ^ 2) / 2)) := by ring
        _ = (1 / T ^ 4) * (Real.exp (-(α * T ^ 2) / 2) / α) := by rw [integral_const_mul, hval]
        _ = Real.exp (-(α * T ^ 2) / 2) * (1 / (α * T ^ 4)) := by field_simp [hα.ne', hT.ne']
    · -- `∫_T^∞ e^{-α t²/2} / t³ dt ≤ (1 / (2 T²)) e^{-α T²/2}`:
      have hint_inv3 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 3) (Ioi T) volume := by
        have h := integrableOn_Ioi_rpow_of_lt (a := -3) (c := T) (by norm_num) hT
        refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have ht0 : 0 < t := hT.trans ht
        dsimp only
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast, one_div]
      have hval : ∫ t in Ioi T, (1 : ℝ) / t ^ 3 = 1 / (2 * T ^ 2) := by
        have hd : ∀ t ∈ Ici T, HasDerivAt (fun x : ℝ => -(1 / (2 * x ^ 2))) (1 / t ^ 3) t := fun t ht => by
          have ht0 : 0 < t := hT.trans_le ht
          have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
            have := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
            exact this.congr_deriv (by ring)
          refine (((hasDerivAt_const t (1 : ℝ)).div h1 (by positivity)).neg).congr_deriv ?_
          field_simp [ht0.ne']; ring
        have htend : Tendsto (fun x : ℝ => -(1 / (2 * x ^ 2))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => 2 * x ^ 2) atTop atTop :=
            Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num))
          have h2 : Tendsto (fun x : ℝ => -(1 / (2 * x ^ 2))) atTop (𝓝 (-0)) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1).neg
          simpa only [neg_zero] using h2
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_inv3 htend
        rw [hftc]; ring
      calc ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 3
          ≤ ∫ t in Ioi T, Real.exp (-(α * T ^ 2) / 2) * (1 / t ^ 3) := by
            refine setIntegral_mono_on hint3 (hint_inv3.const_mul _) measurableSet_Ioi fun t ht => ?_
            have ht_gt : T < t := ht
            have ht0 : 0 < t := hT.trans ht_gt
            have htsq : T ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hT.le ht_gt.le 2
            have he : Real.exp (-(α * t ^ 2) / 2) ≤ Real.exp (-(α * T ^ 2) / 2) :=
              Real.exp_le_exp.mpr (by nlinarith [hα])
            calc Real.exp (-(α * t ^ 2) / 2) / t ^ 3 = Real.exp (-(α * t ^ 2) / 2) * (1 / t ^ 3) := by ring
              _ ≤ Real.exp (-(α * T ^ 2) / 2) * (1 / t ^ 3) := mul_le_mul_of_nonneg_right he (by positivity)
        _ = Real.exp (-(α * T ^ 2) / 2) * (1 / (2 * T ^ 2)) := by rw [integral_const_mul, hval]

lemma I_cos_cubic_even (u s width : ℝ) : I_cos_cubic (-u) s width = I_cos_cubic u s width := by
  unfold I_cos_cubic
  simp only [abs_neg, neg_sq, neg_mul, Real.cos_neg]

lemma integrableOn_I_cos_cubic_integrand {u s T : ℝ} (hu : u ≠ 0) (hs : 0 < s) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 3)) (Ioi T) volume := by
  have hdom : IntegrableOn (fun t : ℝ => (1 / T) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2)) (Ioi T) volume :=
    (integrableOn_exp_div_sq hT (sq_pos_of_pos hs)).const_mul (1 / T)
  have hmeas : AEStronglyMeasurable (fun t : ℝ =>
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 3)) (volume.restrict (Ioi T)) := by
    have h1 : Continuous (fun t : ℝ => |Real.cos (u * t)| ^ (1 / u ^ 2)) :=
      Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
    have hcont : ContinuousOn (fun t : ℝ =>
        Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 3)) (Ioi T) :=
      ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
        (ContinuousOn.div h1.continuousOn (Continuous.continuousOn (by fun_prop))
          (fun t ht => (pow_pos (hT.trans ht) 3).ne'))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht_gt : T < t := ht
  have ht0 : 0 < t := hT.trans ht_gt
  have hrp_nn : 0 ≤ |Real.cos (u * t)| ^ (1 / u ^ 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hrp_le : |Real.cos (u * t)| ^ (1 / u ^ 2) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hrp_nn (pow_pos ht0 3).le))]
  have ht3 : 1 / t ^ 3 ≤ (1 / T) * (1 / t ^ 2) := by
    rw [show (1 / T) * (1 / t ^ 2) = 1 / (T * t ^ 2) by ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [ht_gt.le, sq_nonneg t])
  calc Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 3)
      ≤ Real.exp (-(s ^ 2 * t ^ 2) / 2) * (1 / t ^ 3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp_le (pow_pos ht0 3).le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(s ^ 2 * t ^ 2) / 2) * ((1 / T) * (1 / t ^ 2)) :=
        mul_le_mul_of_nonneg_left ht3 (Real.exp_pos _).le
    _ = 1 / T * (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) := by ring

/-- Change of variables `τ = u t`: `u²` cancels completely! -/
theorem I_cos_cubic_div_pow_four_eq {u s width : ℝ} (hu : 0 < u) :
    I_cos_cubic u s width / u ^ 4 =
      (4 / (Real.pi * width)) * ∫ τ in Ioi (Real.pi / 2),
        (1 / τ ^ 3) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2) := by
  unfold I_cos_cubic
  rw [abs_of_pos hu]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun τ : ℝ => Real.exp (-(s ^ 2 * (τ / u) ^ 2) / 2) * (|Real.cos τ| ^ (1 / u ^ 2) / (τ / u) ^ 3))
    (Real.pi / (2 * u)) hu
  have hpt : (fun t : ℝ => Real.exp (-(s ^ 2 * (u * t / u) ^ 2) / 2) *
      (|Real.cos (u * t)| ^ (1 / u ^ 2) / (u * t / u) ^ 3)) =
      fun t => Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (1 / u ^ 2) / t ^ 3) := by
    funext t; rw [mul_div_cancel_left₀ t hu.ne']
  have hlim : u * (Real.pi / (2 * u)) = Real.pi / 2 := by field_simp [hu.ne']
  rw [hpt, hlim, smul_eq_mul] at hsub
  rw [hsub]
  have hpull : (4 / (Real.pi * width)) * u ^ 2 *
      (u⁻¹ * ∫ τ in Ioi (Real.pi / 2),
        Real.exp (-(s ^ 2 * (τ / u) ^ 2) / 2) * (|Real.cos τ| ^ (1 / u ^ 2) / (τ / u) ^ 3)) / u ^ 4 =
      (4 / (Real.pi * width)) * (u⁻¹ / u ^ 2 * ∫ τ in Ioi (Real.pi / 2),
        Real.exp (-(s ^ 2 * (τ / u) ^ 2) / 2) * (|Real.cos τ| ^ (1 / u ^ 2) / (τ / u) ^ 3)) := by
    field_simp [hu.ne']
  rw [hpull, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  have h1 : -(s ^ 2 * (τ / u) ^ 2) / 2 = -(s ^ 2 * τ ^ 2) / (2 * u ^ 2) := by
    field_simp [hu.ne']
  rw [h1]; field_simp [hu.ne']

/-- **Global Monotonicity of `u ↦ I_cos_cubic(u; s, width) / u⁴` for ALL `u > 0`:**
every factor in the `τ`-integrand is increasing in `u > 0` (no `u_mono` restriction needed!). -/
theorem I_cos_cubic_div_pow_four_mono {s width u₁ u₂ : ℝ}
    (hs : 0 < s) (hw : 0 < width) (hu₁ : 0 < u₁) (h12 : u₁ ≤ u₂) :
    I_cos_cubic u₁ s width / u₁ ^ 4 ≤ I_cos_cubic u₂ s width / u₂ ^ 4 := by
  have hu₂ : 0 < u₂ := hu₁.trans_le h12
  rw [I_cos_cubic_div_pow_four_eq hu₁, I_cos_cubic_div_pow_four_eq hu₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : ∀ {u : ℝ}, 0 < u → IntegrableOn (fun τ : ℝ =>
      (1 / τ ^ 3) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2))
      (Ioi (Real.pi / 2)) volume := by
    intro u hu
    have hdom : IntegrableOn (fun τ : ℝ => (1 / (Real.pi / 2) ^ 3) *
        Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2)) (Ioi (Real.pi / 2)) volume :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < s ^ 2 / (2 * u ^ 2))).const_mul _).integrableOn
    have hmeas : AEStronglyMeasurable (fun τ : ℝ =>
        (1 / τ ^ 3) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2))
        (volume.restrict (Ioi (Real.pi / 2))) := by
      have h1 : Continuous (fun τ : ℝ => |Real.cos τ| ^ (1 / u ^ 2)) :=
        Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
      have hcont : ContinuousOn (fun τ : ℝ =>
          (1 / τ ^ 3) * Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u ^ 2)) * |Real.cos τ| ^ (1 / u ^ 2))
          (Ioi (Real.pi / 2)) :=
        (ContinuousOn.mul
          (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
            (fun τ hτ => (pow_pos ((by positivity : (0 : ℝ) < Real.pi / 2).trans hτ) 3).ne'))
          (Continuous.continuousOn (by fun_prop))).mul h1.continuousOn
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => ?_)
    have hτ' : Real.pi / 2 < τ := hτ
    have hτpos : 0 < τ := (by positivity : (0 : ℝ) < Real.pi / 2).trans hτ'
    have hrp_nn : 0 ≤ |Real.cos τ| ^ (1 / u ^ 2) := Real.rpow_nonneg (abs_nonneg _) _
    have hrp_le : |Real.cos τ| ^ (1 / u ^ 2) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hinv : 1 / τ ^ 3 ≤ 1 / (Real.pi / 2) ^ 3 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hτ'.le 3)
    have heq : -(s ^ 2 * τ ^ 2) / (2 * u ^ 2) = -(s ^ 2 / (2 * u ^ 2)) * τ ^ 2 := by ring
    rw [heq]
    calc (1 / τ ^ 3) * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) * |Real.cos τ| ^ (1 / u ^ 2)
        ≤ (1 / (Real.pi / 2) ^ 3) * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le) hrp_le hrp_nn (by positivity)
      _ = 1 / (Real.pi / 2) ^ 3 * Real.exp (-(s ^ 2 / (2 * u ^ 2)) * τ ^ 2) := by ring
  refine setIntegral_mono_on (hint hu₁) (hint hu₂) measurableSet_Ioi fun τ hτ => ?_
  have hτpos : 0 < τ := (by positivity : (0 : ℝ) < Real.pi / 2).trans hτ
  have hu_sq : u₁ ^ 2 ≤ u₂ ^ 2 := pow_le_pow_left₀ hu₁.le h12 2
  have hinv_le : 1 / u₂ ^ 2 ≤ 1 / u₁ ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hu₁) hu_sq
  have hexp_le : Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u₁ ^ 2)) ≤ Real.exp (-(s ^ 2 * τ ^ 2) / (2 * u₂ ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : s ^ 2 * τ ^ 2 / (2 * u₂ ^ 2) ≤ s ^ 2 * τ ^ 2 / (2 * u₁ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    rw [neg_div, neg_div]; linarith
  have hcos_le : |Real.cos τ| ^ (1 / u₁ ^ 2) ≤ |Real.cos τ| ^ (1 / u₂ ^ 2) := by
    by_cases hc : Real.cos τ = 0
    · rw [hc, abs_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hc) (Real.abs_cos_le_one _) hinv_le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hcos_le
    (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)

/-! ## 5. Witness-Driven `NEW_c` Soundness (`verify_direct_c_witness_arb`) -/

set_option maxHeartbeats 600000 in
/-- General `NEW_c` Fourier inequality for a normalized Rademacher sum `W = ∑ uⱼ Xⱼ`:
given `T_cut = π / (2 δ)`, `M_body_ub` bounding the positive-kernel body integral,
`M_cos_ub` bounding `min(I_cos(uⱼ; s)/uⱼ⁴, I_cos_cubic(uⱼ; s, b-a)/uⱼ⁴)`, and `I_exp_ub` bounding
`(4/π) ∫_{T_cut}^∞ |K_{a,b}(t)| e^{-(1+s²)t²/2} dt`:
`E[ψ_{a,b}(W)] ≤ (G̃(σ, b) - G̃(σ, a))/(b - a) + I_exp_ub + (M_body_ub + M_cos_ub) ∑ uⱼ⁴`. -/
theorem newc_fourier_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {a b δ s I_exp_ub M_body_ub M_cos_ub : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hδ : 0 < δ) (hs : 0 < s)
    (hnorm : ∑ j : ι, u j ^ 2 = 1) (hcap : ∀ j, |u j| ≤ δ)
    (hIexp : (4 / Real.pi) * ∫ t in Ioi (Real.pi / (2 * δ)),
      |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) ≤ I_exp_ub)
    (hMbody : (2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * δ)),
      max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
        (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8) ≤ M_body_ub)
    (hMcos : ∀ j : ι, u j ≠ 0 →
      min (I_cos (u j) s / u j ^ 4) (I_cos_cubic (u j) s (b - a) / u j ^ 4) ≤ M_cos_ub) :
    E (fun x => psi_ab a b (radSum u x)) -
      (G_tilde (Real.sqrt (1 + s ^ 2)) b - G_tilde (Real.sqrt (1 + s ^ 2)) a) / (b - a) ≤
      I_exp_ub + (M_body_ub + M_cos_ub) * ∑ j : ι, u j ^ 4 := by
  have hjensen : E (fun x => psi_ab a b (radSum u x)) ≤
      E (fun x => gaussExpect (fun z => psi_ab a b (radSum u x + s * z))) :=
    E_mono fun x => psi_ab_le_gaussExpect ha hab hs (radSum u x)
  have hf := E_psi_ab_gauss_sub_eq u ha hab hs
  set T : ℝ := Real.pi / (2 * δ)
  have hT : 0 < T := div_pos Real.pi_pos (by positivity)
  set F : ℝ → ℝ := fun t =>
    K_ab a b t * Real.exp (-(s ^ 2 * t ^ 2) / 2) * (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))
  -- `F` is integrable on `Ioi 0`:
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) volume := by
    have hprod : IntegrableOn (fun t : ℝ =>
        ((1 - ∏ j, Real.cos (u j * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
      have hsum : IntegrableOn (fun t : ℝ =>
          (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (0 * t) *
            Real.exp (-(s ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι) (Ioi (0 : ℝ)) volume :=
        (integrable_finsetSum Finset.univ fun x _ =>
          integrableOn_one_sub_cos_div_sq_mul_exp 0 hs (radSum u x)).div_const _
      refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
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
      have hcomm : ∏ j, Real.cos (t * u j) = ∏ j, Real.cos (u j * t) :=
        Finset.prod_congr rfl fun j _ => by rw [mul_comm]
      rw [hcomm]; ring
    have hexp : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
      have hb : 0 < s ^ 2 / 2 := by positivity
      have hd : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume :=
        (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by
          dsimp only; rw [show -(s ^ 2 / 2) * t ^ 2 = -(s ^ 2 * t ^ 2) / 2 by ring])).const_mul _).integrableOn
      refine hd.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
        have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
      have h1 : |1 - Real.exp (-(t ^ 2) / 2)| / t ^ 2 ≤ 1 / 2 := by
        rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos ht)]; linarith
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hdom : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2) +
        ((1 - ∏ j, Real.cos (u j * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume :=
      hexp.add hprod
    have hmeas : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) := by
      have hK_eq : EqOn (K_ab a b)
          (fun t => Real.cos (((a + b) / 2) * t) * (Real.sin (((b - a) / 2) * t) / (((b - a) / 2) * t)) / t ^ 2)
          (Ioi (0 : ℝ)) := fun t ht => by
        have ht0 : 0 < t := ht
        have hba : 0 < b - a := sub_pos.mpr hab
        dsimp only; unfold K_ab sincReal; rw [if_neg (by positivity)]
      have hK_cont : ContinuousOn (K_ab a b) (Ioi (0 : ℝ)) := by
        refine ContinuousOn.congr ?_ hK_eq
        refine ContinuousOn.div ?_ (Continuous.continuousOn (by fun_prop))
          (fun t ht => (sq_pos_of_pos ht).ne')
        refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
        exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
          (Continuous.continuousOn (by fun_prop)) (fun t ht => by
            have ht0 : 0 < t := ht
            have hba : 0 < b - a := sub_pos.mpr hab; positivity)
      exact ((hK_cont.mul (Continuous.continuousOn (by fun_prop))).mul
        (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hK1 : |K_ab a b t| ≤ 1 / t ^ 2 := (abs_K_ab_le hab ht).trans (min_le_left _ _)
    have hdiff : |Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)| ≤
        (1 - Real.exp (-(t ^ 2) / 2)) + (1 - ∏ j, Real.cos (u j * t)) := by
      have h1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have h2 : ∏ j, Real.cos (u j * t) ≤ 1 := by
        calc ∏ j, Real.cos (u j * t) ≤ |∏ j, Real.cos (u j * t)| := le_abs_self _
          _ = ∏ j, |Real.cos (u j * t)| := Finset.abs_prod _ _
          _ ≤ ∏ _j : ι, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
          _ = 1 := Finset.prod_const_one
      have heq : Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t) =
          (1 - ∏ j, Real.cos (u j * t)) - (1 - Real.exp (-(t ^ 2) / 2)) := by ring
      rw [heq]
      calc |(1 - ∏ j, Real.cos (u j * t)) - (1 - Real.exp (-(t ^ 2) / 2))|
          ≤ |1 - ∏ j, Real.cos (u j * t)| + |1 - Real.exp (-(t ^ 2) / 2)| := abs_sub _ _
        _ = (1 - ∏ j, Real.cos (u j * t)) + (1 - Real.exp (-(t ^ 2) / 2)) := by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        _ = (1 - Real.exp (-(t ^ 2) / 2)) + (1 - ∏ j, Real.cos (u j * t)) := by ring
    calc |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)|
        ≤ (1 / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            ((1 - Real.exp (-(t ^ 2) / 2)) + (1 - ∏ j, Real.cos (u j * t))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le) hdiff (abs_nonneg _) (by positivity)
      _ = (1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2 * Real.exp (-(s ^ 2 * t ^ 2) / 2) +
          (1 - ∏ j, Real.cos (u j * t)) / t ^ 2 * Real.exp (-(s ^ 2 * t ^ 2) / 2) := by ring
  -- Split `Ioi 0 = Ioc 0 T ∪ Ioi T`:
  have hsplit_int : ∫ t in Ioi (0 : ℝ), F t = (∫ t in Ioc 0 T, F t) + (∫ t in Ioi T, F t) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi hT.le))]
  -- Part A: Body `[0, T]`:
  have hbody : (2 / Real.pi) * ∫ t in Ioc 0 T, F t ≤ M_body_ub * ∑ j : ι, u j ^ 4 := by
    have hS4_nn : 0 ≤ ∑ j : ι, u j ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
    have hpt : ∀ t ∈ Ioc (0 : ℝ) T, F t ≤
        (∑ j : ι, u j ^ 4) *
          (max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
            (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)) := by
      intro t ht
      have hp_mem : ∀ j ∈ (Finset.univ : Finset ι),
          0 ≤ Real.exp (u j ^ 2 * t ^ 2 / 2) * Real.cos (u j * t) ∧
          Real.exp (u j ^ 2 * t ^ 2 / 2) * Real.cos (u j * t) ≤ 1 := fun j _ => by
        have hut : |u j * t| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos ht.1]
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp ht.2
          have h2 : |u j| * t ≤ δ * t := mul_le_mul_of_nonneg_right (hcap j) ht.1.le
          linarith
        have hcos := cos_le_exp_neg_sq_div_two hut
        refine ⟨mul_nonneg (Real.exp_pos _).le hcos.1, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hcos.2 (Real.exp_pos (u j ^ 2 * t ^ 2 / 2)).le
        rw [← Real.exp_add, show u j ^ 2 * t ^ 2 / 2 + -((u j * t) ^ 2) / 2 = 0 by ring, Real.exp_zero] at hmul
        exact hmul
      have htele := one_sub_prod_le_sum Finset.univ
        (fun j => Real.exp (u j ^ 2 * t ^ 2 / 2) * Real.cos (u j * t))
        (fun j hj => (hp_mem j hj).1) (fun j hj => (hp_mem j hj).2)
      have hprod_exp : Real.exp (-(t ^ 2) / 2) *
          ∏ j : ι, (Real.exp (u j ^ 2 * t ^ 2 / 2) * Real.cos (u j * t)) =
          ∏ j : ι, Real.cos (u j * t) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add]
        have hsum_u : ∑ j : ι, u j ^ 2 * t ^ 2 / 2 = t ^ 2 / 2 := by
          have : ∑ j : ι, u j ^ 2 * t ^ 2 / 2 = (∑ j : ι, u j ^ 2) * (t ^ 2 / 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [this, hnorm, one_mul]
        rw [hsum_u, show -(t ^ 2) / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]
      have hdiff_nn : 0 ≤ Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t) := by
        have heq : Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t) =
            Real.exp (-(t ^ 2) / 2) * (1 - ∏ j, (Real.exp (u j ^ 2 * t ^ 2 / 2) * Real.cos (u j * t))) := by
          rw [mul_sub, mul_one, hprod_exp]
        rw [heq]; exact mul_nonneg (Real.exp_pos _).le htele.1
      have hdiff_le : Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t) ≤
          Real.exp (-(t ^ 2) / 2) * ((∑ j : ι, u j ^ 4) *
            (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)) := by
        have heq : Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t) =
            Real.exp (-(t ^ 2) / 2) * (1 - ∏ j, (Real.exp (u j ^ 2 * t ^ 2 / 2) * Real.cos (u j * t))) := by
          rw [mul_sub, mul_one, hprod_exp]
        rw [heq]
        refine mul_le_mul_of_nonneg_left (htele.2.trans ?_) (Real.exp_pos _).le
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        have hut : |u j * t| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos ht.1]
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp ht.2
          have h2 : |u j| * t ≤ δ * t := mul_le_mul_of_nonneg_right (hcap j) ht.1.le
          linarith
        have hp := body_poly_bound hut
        have hu2 : u j ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs (u j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap j) 2
        have hu4 : u j ^ 4 ≤ δ ^ 4 := by
          rw [show u j ^ 4 = (u j ^ 2) ^ 2 by ring, show δ ^ 4 = (δ ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (sq_nonneg _) hu2 2
        have hp' : 1 - Real.exp (u j ^ 2 * t ^ 2 / 2) * Real.cos (u j * t) ≤
            u j ^ 4 * (t ^ 4 / 12 + u j ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * u j ^ 4 * t ^ 8) := by
          have hp1 : 1 - Real.exp (u j ^ 2 * t ^ 2 / 2) * Real.cos (u j * t) ≤
              (u j * t) ^ 4 / 12 + (u j * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u j * t) ^ 8 := by
            simpa [mul_pow] using hp
          have : (u j * t) ^ 4 / 12 + (u j * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u j * t) ^ 8 =
              u j ^ 4 * (t ^ 4 / 12 + u j ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * u j ^ 4 * t ^ 8) := by ring
          linarith
        refine hp'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have ht6 : 0 ≤ t ^ 6 := by positivity
        have ht8 : 0 ≤ t ^ 8 := by positivity
        nlinarith
      dsimp only [F]
      calc K_ab a b t * Real.exp (-(s ^ 2 * t ^ 2) / 2) * (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))
          ≤ max (K_ab a b t) 0 * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
              (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hdiff_nn
        _ ≤ max (K_ab a b t) 0 * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
              (Real.exp (-(t ^ 2) / 2) * ((∑ j : ι, u j ^ 4) *
                (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8))) :=
            mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
        _ = (∑ j : ι, u j ^ 4) * (max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)) := by
            have he : Real.exp (-(s ^ 2 * t ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) =
                Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
            calc max (K_ab a b t) 0 * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
                  (Real.exp (-(t ^ 2) / 2) * ((∑ j : ι, u j ^ 4) *
                    (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)))
                = (∑ j : ι, u j ^ 4) * (max (K_ab a b t) 0 *
                    (Real.exp (-(s ^ 2 * t ^ 2) / 2) * Real.exp (-(t ^ 2) / 2)) *
                    (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)) := by ring
              _ = _ := by rw [he]
    have hint_body : IntegrableOn (fun t : ℝ =>
        max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)) (Ioc 0 T) volume := by
      have hdom : IntegrableOn (fun t : ℝ =>
          Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
            (t ^ 2 / 12 + δ ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 6)) (Ioc 0 T) volume :=
        (Continuous.intervalIntegrable (by fun_prop) 0 T).1
      have hmeas : AEStronglyMeasurable (fun t : ℝ =>
          max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
            (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8))
          (volume.restrict (Ioc 0 T)) := by
        have hK_eq : EqOn (K_ab a b)
            (fun t => Real.cos (((a + b) / 2) * t) * (Real.sin (((b - a) / 2) * t) / (((b - a) / 2) * t)) / t ^ 2)
            (Ioc 0 T) := fun t ht => by
          have ht0 : 0 < t := ht.1; have hba : 0 < b - a := sub_pos.mpr hab
          unfold K_ab sincReal; rw [if_neg (by positivity)]
        have hK_cont : ContinuousOn (K_ab a b) (Ioc 0 T) := by
          refine ContinuousOn.congr ?_ hK_eq
          refine ContinuousOn.div ?_ (Continuous.continuousOn (by fun_prop))
            (fun t ht => (sq_pos_of_pos ht.1).ne')
          refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
          exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
            (Continuous.continuousOn (by fun_prop)) (fun t ht => by
              have ht0 : 0 < t := ht.1; have hba : 0 < b - a := sub_pos.mpr hab; positivity)
        have hK_max : ContinuousOn (fun t => max (K_ab a b t) 0) (Ioc 0 T) :=
          continuous_max.comp_continuousOn (hK_cont.prodMk continuousOn_const)
        exact ((hK_max.mul (Continuous.continuousOn (by fun_prop))).mul
          (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioc
      refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) (by positivity))]
      have hKm : max (K_ab a b t) 0 ≤ 1 / t ^ 2 :=
        max_le ((le_abs_self _).trans ((abs_K_ab_le hab ht.1).trans (min_le_left _ _))) (by positivity)
      calc max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
            (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)
          ≤ (1 / t ^ 2) * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKm (Real.exp_pos _).le) (by positivity)
        _ = Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              (t ^ 2 / 12 + δ ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 6) := by
            field_simp [ht.1.ne']
    have hmono := setIntegral_mono_on (hF_int.mono_set Ioc_subset_Ioi_self)
      (hint_body.const_mul _) measurableSet_Ioc hpt
    rw [integral_const_mul] at hmono
    calc (2 / Real.pi) * ∫ t in Ioc 0 T, F t
        ≤ (2 / Real.pi) * ((∑ j : ι, u j ^ 4) * ∫ t in Ioc 0 T,
            max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((2 / Real.pi) * ∫ t in Ioc 0 T,
            max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)) * ∑ j : ι, u j ^ 4 := by ring
      _ ≤ M_body_ub * ∑ j : ι, u j ^ 4 := mul_le_mul_of_nonneg_right hMbody hS4_nn
  -- Part B: Tail `[T, ∞)` via weighted AM–GM on nonzero coordinates:
  have htail : (2 / Real.pi) * ∫ t in Ioi T, F t ≤ I_exp_ub + M_cos_ub * ∑ j : ι, u j ^ 4 := by
    let supp : Finset ι := Finset.univ.filter (fun j => u j ≠ 0)
    have hnorm_s : ∑ j ∈ supp, u j ^ 2 = 1 := by
      rw [← hnorm]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have : u j = 0 := by simpa [supp] using hj
      simp [this]
    have hS4_s : ∑ j ∈ supp, u j ^ 4 = ∑ j : ι, u j ^ 4 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have : u j = 0 := by simpa [supp] using hj
      simp [this]
    have hpt : ∀ t ∈ Ioi T, F t ≤
        |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) +
          ∑ j ∈ supp, u j ^ 2 * (|K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            |Real.cos (u j * t)| ^ (1 / u j ^ 2)) := by
      intro t ht
      have hamgm : |∏ j : ι, Real.cos (u j * t)| ≤
          ∑ j ∈ supp, u j ^ 2 * |Real.cos (u j * t)| ^ (1 / u j ^ 2) := by
        have hgm := Real.geom_mean_le_arith_mean_weighted supp
          (fun j => u j ^ 2) (fun j => |Real.cos (u j * t)| ^ (1 / u j ^ 2))
          (fun _ _ => sq_nonneg _) hnorm_s (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        have hprod_eq : ∏ j ∈ supp, (|Real.cos (u j * t)| ^ (1 / u j ^ 2)) ^ (u j ^ 2) =
            |∏ j : ι, Real.cos (u j * t)| := by
          rw [Finset.abs_prod]
          have hsub : ∏ j ∈ supp, |Real.cos (u j * t)| = ∏ j : ι, |Real.cos (u j * t)| := by
            refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
            have : u j = 0 := by simpa [supp] using hj
            simp [this]
          rw [← hsub]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
          rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (sq_pos_of_ne_zero hne).ne', Real.rpow_one]
        rwa [hprod_eq] at hgm
      have hdiff : |Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)| ≤
          Real.exp (-(t ^ 2) / 2) + ∑ j ∈ supp, u j ^ 2 * |Real.cos (u j * t)| ^ (1 / u j ^ 2) := by
        calc |Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)|
            ≤ |Real.exp (-(t ^ 2) / 2)| + |∏ j, Real.cos (u j * t)| := abs_sub _ _
          _ = Real.exp (-(t ^ 2) / 2) + |∏ j, Real.cos (u j * t)| := by rw [abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp (-(t ^ 2) / 2) + ∑ j ∈ supp, u j ^ 2 * |Real.cos (u j * t)| ^ (1 / u j ^ 2) :=
              add_le_add_right hamgm _
      dsimp only [F]
      calc K_ab a b t * Real.exp (-(s ^ 2 * t ^ 2) / 2) * (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))
          ≤ |K_ab a b t * Real.exp (-(s ^ 2 * t ^ 2) / 2) * (Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t))| :=
            le_abs_self _
        _ = |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.exp (-(t ^ 2) / 2) - ∏ j, Real.cos (u j * t)| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
              (Real.exp (-(t ^ 2) / 2) + ∑ j ∈ supp, u j ^ 2 * |Real.cos (u j * t)| ^ (1 / u j ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiff (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        _ = |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) +
              ∑ j ∈ supp, u j ^ 2 * (|K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
                |Real.cos (u j * t)| ^ (1 / u j ^ 2)) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            · rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            · exact Finset.sum_congr rfl fun j _ => by ring
    have hint1 : IntegrableOn (fun t : ℝ => |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2))
        (Ioi T) volume := integrableOn_abs_K_ab_mul_exp hab hT (by positivity)
    have hint_j : ∀ j ∈ supp, IntegrableOn (fun t : ℝ =>
        |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2))
        (Ioi T) volume := fun j hj => by
      have hne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hdom := integrableOn_abs_K_ab_mul_exp hab hT (sq_pos_of_pos hs)
      have hmeas : AEStronglyMeasurable (fun t : ℝ =>
          |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2))
          (volume.restrict (Ioi T)) := by
        have h1 : Continuous (fun t : ℝ => |Real.cos (u j * t)| ^ (1 / u j ^ 2)) :=
          Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
        exact (hdom.aestronglyMeasurable.mul h1.aestronglyMeasurable)
      refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_)
      have hrp_nn : 0 ≤ |Real.cos (u j * t)| ^ (1 / u j ^ 2) := Real.rpow_nonneg (abs_nonneg _) _
      have hrp_le : |Real.cos (u j * t)| ^ (1 / u j ^ 2) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hrp_nn)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hrp_le
    have hint2 : ∀ j ∈ supp, IntegrableOn (fun t : ℝ =>
        u j ^ 2 * (|K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2)))
        (Ioi T) volume := fun j hj => (hint_j j hj).const_mul (u j ^ 2)
    have hsum_int : IntegrableOn (fun t : ℝ =>
        |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) +
          ∑ j ∈ supp, u j ^ 2 * (|K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            |Real.cos (u j * t)| ^ (1 / u j ^ 2))) (Ioi T) volume :=
      (hint1.add (integrable_finsetSum supp hint2)).congr_fun (fun _ _ => rfl) measurableSet_Ioi
    have hmono := setIntegral_mono_on (hF_int.mono_set (Ioi_subset_Ioi hT.le)) hsum_int measurableSet_Ioi hpt
    rw [integral_add hint1 (integrable_finsetSum supp hint2), integral_finsetSum supp hint2] at hmono
    have hper_j : ∀ j ∈ supp,
        (2 / Real.pi) * ∫ t in Ioi T, u j ^ 2 *
          (|K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2)) ≤
        u j ^ 2 * ((2 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2)) +
        u j ^ 4 * min (I_cos (u j) s / u j ^ 4) (I_cos_cubic (u j) s (b - a) / u j ^ 4) := by
      intro j hj
      have hne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hu_pos : 0 < |u j| := abs_pos.mpr hne
      set Tj : ℝ := Real.pi / (2 * |u j|)
      have hT_le_Tj : T ≤ Tj := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hcap j])
      have hunion : Ioi T = Ioc T Tj ∪ Ioi Tj := (Ioc_union_Ioi_eq_Ioi hT_le_Tj).symm
      rw [integral_const_mul]
      conv_lhs => rw [hunion]
      rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hint_j j hj).mono_set Ioc_subset_Ioi_self) ((hint_j j hj).mono_set (Ioi_subset_Ioi hT_le_Tj))]
      have hp1 : ∫ t in Ioc T Tj, |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            |Real.cos (u j * t)| ^ (1 / u j ^ 2) ≤
          ∫ t in Ioi T, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) := by
        calc ∫ t in Ioc T Tj, |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
              |Real.cos (u j * t)| ^ (1 / u j ^ 2)
            ≤ ∫ t in Ioc T Tj, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) := by
              refine setIntegral_mono_on ((hint_j j hj).mono_set Ioc_subset_Ioi_self)
                (hint1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
              have ht0 : 0 < t := hT.trans ht.1
              have hut : |u j * t| ≤ Real.pi / 2 := by
                rw [abs_mul, abs_of_pos ht0]
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u j|)).mp ht.2; linarith
              have hcos := cos_le_exp_neg_sq_div_two hut
              have hrp : |Real.cos (u j * t)| ^ (1 / u j ^ 2) ≤ Real.exp (-(t ^ 2) / 2) := by
                rw [abs_of_nonneg hcos.1]
                calc Real.cos (u j * t) ^ (1 / u j ^ 2)
                    ≤ (Real.exp (-((u j * t) ^ 2) / 2)) ^ (1 / u j ^ 2) :=
                      Real.rpow_le_rpow hcos.1 hcos.2 (by positivity)
                  _ = Real.exp (-(t ^ 2) / 2) := by rw [← Real.exp_mul]; congr 1; field_simp [hne]
              calc |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2)
                  ≤ |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) :=
                    mul_le_mul_of_nonneg_left hrp (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
                _ = |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) := by
                    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ ∫ t in Ioi T, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) :=
              setIntegral_mono_set hint1
                (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
                (Eventually.of_forall Ioc_subset_Ioi_self)
      have hp2 : (2 / Real.pi) * (u j ^ 2 * ∫ t in Ioi Tj,
            |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2)) ≤
          u j ^ 4 * min (I_cos (u j) s / u j ^ 4) (I_cos_cubic (u j) s (b - a) / u j ^ 4) := by
        have hu4 : 0 < u j ^ 4 := by positivity
        rw [mul_min_of_nonneg _ _ hu4.le, mul_div_cancel₀ _ hu4.ne', mul_div_cancel₀ _ hu4.ne']
        refine le_min ?_ ?_
        · unfold I_cos
          have hle : ∫ t in Ioi Tj, |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
                |Real.cos (u j * t)| ^ (1 / u j ^ 2) ≤
              ∫ t in Ioi Tj, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u j * t)| ^ (1 / u j ^ 2) / t ^ 2) := by
            refine setIntegral_mono_on ((hint_j j hj).mono_set (Ioi_subset_Ioi hT_le_Tj))
              (integrableOn_I_cos_integrand hne hs (hT.trans_le hT_le_Tj)) measurableSet_Ioi fun t ht => ?_
            have hK1 := (abs_K_ab_le hab ((hT.trans_le hT_le_Tj).trans ht)).trans (min_le_left _ _)
            calc |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2)
                ≤ (1 / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le)
                    (Real.rpow_nonneg (abs_nonneg _) _)
              _ = Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u j * t)| ^ (1 / u j ^ 2) / t ^ 2) := by ring
          have hm := mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi) (sq_nonneg (u j)))
          linarith
        · unfold I_cos_cubic
          have hba : 0 < b - a := sub_pos.mpr hab
          have hle : ∫ t in Ioi Tj, |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) *
                |Real.cos (u j * t)| ^ (1 / u j ^ 2) ≤
              ∫ t in Ioi Tj, (2 / (b - a)) *
                (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u j * t)| ^ (1 / u j ^ 2) / t ^ 3)) := by
            refine setIntegral_mono_on ((hint_j j hj).mono_set (Ioi_subset_Ioi hT_le_Tj))
              ((integrableOn_I_cos_cubic_integrand hne hs (hT.trans_le hT_le_Tj)).const_mul _)
              measurableSet_Ioi fun t ht => ?_
            have ht0 : 0 < t := (hT.trans_le hT_le_Tj).trans ht
            have hK2 := (abs_K_ab_le hab ht0).trans (min_le_right _ _)
            calc |K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2)
                ≤ (2 / ((b - a) * t ^ 3)) * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le)
                    (Real.rpow_nonneg (abs_nonneg _) _)
              _ = 2 / (b - a) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u j * t)| ^ (1 / u j ^ 2) / t ^ 3)) := by
                  field_simp [hba.ne', ht0.ne']
          rw [integral_const_mul] at hle
          have hm1 := mul_le_mul_of_nonneg_left hle (sq_nonneg (u j))
          have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
          refine hm2.trans_eq ?_
          dsimp only [Tj]; field_simp [Real.pi_pos.ne', hba.ne']; ring
      have hp1_mul := mul_le_mul_of_nonneg_left hp1
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi) (sq_nonneg (u j)))
      linarith
    have hsum_j : ∑ j ∈ supp, (2 / Real.pi) * ∫ t in Ioi T, u j ^ 2 *
          (|K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2)) ≤
        ((2 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2)) +
        M_cos_ub * ∑ j : ι, u j ^ 4 := by
      calc ∑ j ∈ supp, (2 / Real.pi) * ∫ t in Ioi T, u j ^ 2 *
              (|K_ab a b t| * Real.exp (-(s ^ 2 * t ^ 2) / 2) * |Real.cos (u j * t)| ^ (1 / u j ^ 2))
          ≤ ∑ j ∈ supp, (u j ^ 2 * ((2 / Real.pi) * ∫ t in Ioi T,
                |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2)) +
              u j ^ 4 * min (I_cos (u j) s / u j ^ 4) (I_cos_cubic (u j) s (b - a) / u j ^ 4)) :=
            Finset.sum_le_sum hper_j
        _ ≤ ∑ j ∈ supp, (u j ^ 2 * ((2 / Real.pi) * ∫ t in Ioi T,
                |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2)) +
              u j ^ 4 * M_cos_ub) := by
            refine Finset.sum_le_sum fun j hj => add_le_add_right
              (mul_le_mul_of_nonneg_left (hMcos j (Finset.mem_filter.mp hj).2) (by positivity)) _
        _ = (∑ j ∈ supp, u j ^ 2) * ((2 / Real.pi) * ∫ t in Ioi T,
                |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2)) +
              (∑ j ∈ supp, u j ^ 4) * M_cos_ub := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = ((2 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2)) +
              M_cos_ub * ∑ j : ι, u j ^ 4 := by
            rw [hnorm_s, one_mul, hS4_s, mul_comm (∑ j : ι, u j ^ 4) M_cos_ub]
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    rw [mul_add, Finset.mul_sum] at hmul
    have h2x : (2 / Real.pi * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2)) +
        (2 / Real.pi * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2)) =
        4 / Real.pi * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) := by ring
    linarith
  rw [hsplit_int, mul_add] at hf
  linarith

/-- **Witness-Driven `NEW_c` Direct `2 S₄(c)` Lower Bound (`verify_direct_c_witness_arb`):**
eliminates the `2 β⁴` padding of `F̃_±` and gives a `W₁(d)`-independent `2 S₄(c)` lower bound! -/
theorem direct_c_S4_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo B_hi V_lo a b δ s I_exp_ub M_body_ub M_cos_ub : ℝ}
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo_pos : 0 < V_lo) (hVlo : V_lo ≤ S.v)
    (ha : 0 ≤ a) (hab : a < b) (hδ : 0 < δ) (hs : 0 < s)
    (hδ_ge : min B_hi (1 - B_lo) / Real.sqrt V_lo ≤ δ)
    (hIexp : (4 / Real.pi) * ∫ t in Ioi (Real.pi / (2 * δ)),
      |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) ≤ I_exp_ub)
    (hMbody : (2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * δ)),
      max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
        (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8) ≤ M_body_ub)
    (hMcos : ∀ u : ℝ, 0 < u → u ≤ δ →
      min (I_cos u s / u ^ 4) (I_cos_cubic u s (b - a) / u ^ 4) ≤ M_cos_ub)
    (hCpos : 0 < M_body_ub + M_cos_ub) :
    let σ := Real.sqrt (1 + s ^ 2)
    let lhs := Real.sqrt V_lo - ((a + b) / 2) * (1 - B_lo) -
      (G_tilde σ b - G_tilde σ a) / (b - a) - I_exp_ub
    let s4_min := lhs / (M_body_ub + M_cos_ub)
    s4_min ≤ S.S4c / S.v ^ 2 ∧ (0 ≤ s4_min → 2 * V_lo ^ 2 * s4_min ≤ 2 * S.S4c) := by
  intro σ lhs s4_min
  have hv_pos : 0 < S.v := hVlo_pos.trans_le hVlo
  set sv : ℝ := Real.sqrt S.v
  have hsv_pos : 0 < sv := Real.sqrt_pos.mpr hv_pos
  have hsv2 : sv ^ 2 = S.v := Real.sq_sqrt hv_pos.le
  let u : ι → ℝ := fun j => S.a j / sv
  have hnorm : ∑ j : ι, u j ^ 2 = 1 := by
    have h1 : ∑ j : ι, u j ^ 2 = (∑ j : ι, S.a j ^ 2) / S.v := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by dsimp [u]; rw [div_pow, hsv2]
    rw [h1]; change S.v / S.v = 1; exact div_self hv_pos.ne'
  have hcap : ∀ j : ι, |u j| ≤ δ := fun j => by
    have ha_le : |S.a j| ≤ min B_hi (1 - B_lo) := by
      rw [abs_of_nonneg (S.a_nonneg j)]
      refine le_min ((S.a_le_β j).trans hBhi) ?_
      have hc1 : S.a j ≤ 1 - S.β := by
        have h1 : S.a j = E (fun z => S.c z * chi {j} z) := rfl
        have h2 : E (fun z => S.c z * chi {j} z) ≤ E (fun z => |S.c z|) :=
          E_mono fun z => by
            calc S.c z * chi {j} z ≤ |S.c z * chi {j} z| := le_abs_self _
              _ = |S.c z| * |chi {j} z| := abs_mul _ _
              _ = |S.c z| := by rw [chi_singleton]; cases z j <;> simp [sgn]
        have h3 : E (fun z => |S.c z|) = 1 - S.β := S.E_abs_c
        linarith
      linarith
    have hdiv : |S.a j| / sv ≤ min B_hi (1 - B_lo) / Real.sqrt V_lo := by
      calc |S.a j| / sv ≤ min B_hi (1 - B_lo) / sv := div_le_div_of_nonneg_right ha_le hsv_pos.le
        _ ≤ min B_hi (1 - B_lo) / Real.sqrt V_lo :=
            div_le_div_of_nonneg_left ((abs_nonneg _).trans ha_le) (Real.sqrt_pos.mpr hVlo_pos)
              (Real.sqrt_le_sqrt hVlo)
    calc |u j| = |S.a j| / sv := by dsimp [u]; rw [abs_div, abs_of_pos hsv_pos]
      _ ≤ δ := hdiv.trans hδ_ge
  have hMcos_j : ∀ j : ι, u j ≠ 0 →
      min (I_cos (u j) s / u j ^ 4) (I_cos_cubic (u j) s (b - a) / u j ^ 4) ≤ M_cos_ub := by
    intro j hne
    have hpos : 0 < |u j| := abs_pos.mpr hne
    have h := hMcos |u j| hpos (hcap j)
    rcases le_total 0 (u j) with hnn | hnp
    · rwa [abs_of_nonneg hnn] at h
    · rwa [abs_of_nonpos hnp, I_cos_even, I_cos_cubic_even, show (-u j) ^ 4 = u j ^ 4 by ring] at h
  have hfour := newc_fourier_bound u ha hab hδ hs hnorm hcap hIexp hMbody hMcos_j
  -- Ternary Neyman–Pearson: `sv = E[c (Y/sv)] ≤ ((a+b)/2)(1 - β) + E[ψ_{a,b}(Y/sv)]`:
  have hcorr : E (fun z => S.c z * radSum u z) = sv := by
    have hrad : (fun z => S.c z * radSum u z) = fun z => (1 / sv) * (S.c z * S.Y z) := by
      funext z; unfold FourierSection.Y radSum; dsimp [u]
      have : ∑ j : ι, S.a j / sv * sgn (z j) = (1 / sv) * ∑ j : ι, S.a j * sgn (z j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    rw [hrad, E_smul]
    have hEcY : E (fun z => S.c z * S.Y z) = S.v := by
      unfold FourierSection.Y radSum
      have hrew : (fun z => S.c z * ∑ j : ι, S.a j * sgn (z j)) =
          fun z => ∑ j : ι, S.a j * (S.c z * chi {j} z) := by
        funext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [chi_singleton]; ring
      rw [hrew, E_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [E_smul]; change S.a j * S.a j = S.a j ^ 2; ring
    rw [hEcY, one_div_mul_eq_div]
    field_simp [hsv_pos.ne']; linarith [hsv2]
  have hnp : sv ≤ ((a + b) / 2) * (1 - S.β) + E (fun z => psi_ab a b (radSum u z)) := by
    rw [← hcorr]
    have hpt : ∀ z, S.c z * radSum u z ≤ ((a + b) / 2) * |S.c z| + psi_ab a b (radSum u z) :=
      fun z => ternary_NP_psi_ab (S.hc_vals z) hab (radSum u z)
    have hE := E_mono hpt
    rw [E_add, E_smul, S.E_abs_c] at hE
    exact hE
  have hS4_eq : ∑ j : ι, u j ^ 4 = S.S4c / S.v ^ 2 := by
    unfold FourierSection.S4c pow_sum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [u]; rw [div_pow, show sv ^ 4 = (sv ^ 2) ^ 2 by ring, hsv2]
  have hsv_ge : Real.sqrt V_lo ≤ sv := Real.sqrt_le_sqrt hVlo
  have hmu_nn : 0 ≤ (a + b) / 2 := by linarith
  have h1 : lhs ≤ (M_body_ub + M_cos_ub) * (S.S4c / S.v ^ 2) := by
    rw [← hS4_eq]; dsimp only [lhs, σ]; nlinarith
  have hs4_le : s4_min ≤ S.S4c / S.v ^ 2 := (div_le_iff₀ hCpos).mpr (by linarith)
  refine ⟨hs4_le, fun hnn => ?_⟩
  have hv2_le : V_lo ^ 2 ≤ S.v ^ 2 := pow_le_pow_left₀ hVlo_pos.le hVlo 2
  have hmul : S.v ^ 2 * s4_min ≤ S.S4c := by
    have := (le_div_iff₀ (sq_pos_of_pos hv_pos)).mp hs4_le; linarith
  nlinarith

/-- Box exclusion via `NEW_c`: if `δ² < s4_min`, then no balanced monotone section exists in the box! -/
theorem direct_c_box_exclude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo B_hi V_lo a b δ s I_exp_ub M_body_ub M_cos_ub : ℝ}
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo_pos : 0 < V_lo) (hVlo : V_lo ≤ S.v)
    (ha : 0 ≤ a) (hab : a < b) (hδ : 0 < δ) (hs : 0 < s)
    (hδ_ge : min B_hi (1 - B_lo) / Real.sqrt V_lo ≤ δ)
    (hIexp : (4 / Real.pi) * ∫ t in Ioi (Real.pi / (2 * δ)),
      |K_ab a b t| * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) ≤ I_exp_ub)
    (hMbody : (2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * δ)),
      max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
        (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8) ≤ M_body_ub)
    (hMcos : ∀ u : ℝ, 0 < u → u ≤ δ →
      min (I_cos u s / u ^ 4) (I_cos_cubic u s (b - a) / u ^ 4) ≤ M_cos_ub)
    (hCpos : 0 < M_body_ub + M_cos_ub)
    (hexcl : δ ^ 2 < (Real.sqrt V_lo - ((a + b) / 2) * (1 - B_lo) -
      (G_tilde (Real.sqrt (1 + s ^ 2)) b - G_tilde (Real.sqrt (1 + s ^ 2)) a) / (b - a) - I_exp_ub) /
      (M_body_ub + M_cos_ub)) :
    False := by
  have hs4 := (direct_c_S4_lower_bound S hBlo hBhi hVlo_pos hVlo ha hab hδ hs hδ_ge hIexp hMbody hMcos hCpos).1
  have hv_pos : 0 < S.v := hVlo_pos.trans_le hVlo
  have hS4_ub : S.S4c / S.v ^ 2 ≤ δ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hv_pos)]
    have hcap_a : ∀ j : ι, S.a j ^ 2 ≤ δ ^ 2 * S.v := fun j => by
      have ha_le : S.a j ≤ min B_hi (1 - B_lo) := by
        refine le_min ((S.a_le_β j).trans hBhi) ?_
        have h1 : S.a j ≤ E (fun z => |S.c z|) :=
          E_mono fun z => by
            calc S.c z * chi {j} z ≤ |S.c z * chi {j} z| := le_abs_self _
              _ = |S.c z| * |chi {j} z| := abs_mul _ _
              _ = |S.c z| := by rw [chi_singleton]; cases z j <;> simp [sgn]
        have h2 : E (fun z => |S.c z|) = 1 - S.β := S.E_abs_c
        linarith
      have hdiv : S.a j / Real.sqrt S.v ≤ δ := by
        calc S.a j / Real.sqrt S.v ≤ min B_hi (1 - B_lo) / Real.sqrt S.v :=
              div_le_div_of_nonneg_right ha_le (Real.sqrt_nonneg _)
          _ ≤ min B_hi (1 - B_lo) / Real.sqrt V_lo :=
              div_le_div_of_nonneg_left ((S.a_nonneg j).trans ha_le) (Real.sqrt_pos.mpr hVlo_pos)
                (Real.sqrt_le_sqrt hVlo)
          _ ≤ δ := hδ_ge
      have hsq := pow_le_pow_left₀ (div_nonneg (S.a_nonneg j) (Real.sqrt_nonneg _)) hdiv 2
      rw [div_pow, Real.sq_sqrt hv_pos.le, div_le_iff₀ hv_pos] at hsq
      exact hsq
    calc S.S4c = ∑ j : ι, S.a j ^ 2 * S.a j ^ 2 := Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j : ι, (δ ^ 2 * S.v) * S.a j ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcap_a j) (sq_nonneg _)
      _ = (δ ^ 2 * S.v) * S.v := by rw [← Finset.mul_sum]; rfl
      _ = δ ^ 2 * S.v ^ 2 := by ring
  linarith

end YuQ9.Fourier


