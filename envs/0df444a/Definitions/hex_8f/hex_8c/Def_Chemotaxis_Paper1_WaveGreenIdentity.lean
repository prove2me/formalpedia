-- Prove2me | Definitions.hex_8f.hex_8c.Def_Chemotaxis_Paper1_WaveGreenIdentity
-- name    : Chemotaxis_Paper1_WaveGreenIdentity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:41.543991+00:00
-- url     : https://prove2.me/theorems/8f8c6e28-93f2-5b26-9e50-a685f8bd18f6
-- title:
--   Weighted tail integrals and the Green resolvent identity
-- statement:
--   For a real-valued source $H$ on $\mathbb R$ and a real weight parameter $r$, define $g_r(y)=e^{-ry}H(y)$, $A_r(x)=\int_{(x,\infty)}g_r(y)\,dy$, and $B_r(x)=\int_{(-\infty,x]}g_r(y)\,dy$. The definitions also introduce the factor $e^{rx}$, the split Green expression $w$, and two candidate derivative expressions $w_1$ and $w_2$. Writing $A=e^{r_+x}A_{r_+}(x)$ and $B=e^{r_-x}B_{r_-}(x)$, these expressions are
--   $$
--   w=\delta^{-1}(A+B),\qquad w_1=\delta^{-1}(r_+A+r_-B),\qquad w_2=\delta^{-1}\bigl(r_+^2A+r_-^2B+(r_--r_+)H(x)\bigr).
--   $$
--   If $H$ is continuous, so is $g_r$. If $g_r$ is also integrable on $(t,\infty)$ for every real $t$, then $A_r'=-g_r$ and $(e^{rx}A_r)'=re^{rx}A_r-H$. If instead $g_r$ is integrable on $(-\infty,t]$ for every real $t$, then $B_r'=g_r$ and $(e^{rx}B_r)'=re^{rx}B_r+H$. The exponential factor has derivative $re^{rx}$ for all real $r$ and $x$. With $H$ continuous and both tail integrability conditions at the respective roots, $w'=w_1$ and $w_1'=w_2$ everywhere. For $\lambda>0$, the defined expressions satisfy $w_2+cw_1-\lambda w=-H$ pointwise.
--
--   These definitions and auxiliary identities give the pointwise equation $w''+cw'-\lambda w=-H$ under the stated differentiability hypotheses, with the contribution from the junction appearing in the second derivative.
-- source:
--   Chemotaxis/Paper1/WaveGreenIdentity.lean, lines 30-232, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d3.hex_d5.Def_Chemotaxis_Paper1_WaveAuxMap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- Weighted integrand `g_r(y) = e^{−r y}·H(y)`. -/
def gWeight (r : ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (-r * y) * H y
theorem gWeight_continuous {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H) :
    Continuous (gWeight r H) := by
  unfold gWeight
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hH
/-- Upper tail `∫_x^∞ e^{−r y} H(y) dy`. -/
def tailHi (r : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, gWeight r H y
/-- Lower tail `∫_{−∞}^x e^{−r y} H(y) dy`. -/
def tailLo (r : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Iic x, gWeight r H y
/-- The variation-of-parameters convolution `w = −(Kλ ∗ H)`, explicit split form. -/
def greenConv (c lam : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  (greenDelta c lam)⁻¹ *
    (Real.exp (greenRootPlus c lam * x) * tailHi (greenRootPlus c lam) H x
      + Real.exp (greenRootMinus c lam * x) * tailLo (greenRootMinus c lam) H x)
/-- `d/dx ∫_x^∞ g = −g(x)`, via `∫_x^∞ g = ∫_0^∞ g − ∫_0^x g`. -/
theorem tailHi_hasDerivAt {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hInt : ∀ t : ℝ, IntegrableOn (gWeight r H) (Ioi t)) (x : ℝ) :
    HasDerivAt (tailHi r H) (-(gWeight r H x)) x := by
  have hcong : tailHi r H =ᶠ[𝓝 x]
      fun u => tailHi r H 0 - ∫ y in (0)..u, gWeight r H y := by
    filter_upwards with u
    have hsub := integral_Ioi_sub_Ioi' (f := gWeight r H) (μ := volume)
      (a := 0) (b := u) (hInt 0) (hInt u)
    -- hsub : ∫ Ioi 0 − ∫ Ioi u = ∫ 0..u
    simp only [tailHi]
    linarith [hsub]
  have hftc : HasDerivAt (fun u => ∫ y in (0)..u, gWeight r H y) (gWeight r H x) x :=
    ((gWeight_continuous (r := r) hH).integral_hasStrictDerivAt 0 x).hasDerivAt
  have := (hasDerivAt_const x (tailHi r H 0)).sub hftc
  simpa using this.congr_of_eventuallyEq hcong
/-- `d/dx ∫_{−∞}^x g = g(x)`, via `∫_{−∞}^x g = ∫_{−∞}^0 g + ∫_0^x g`. -/
theorem tailLo_hasDerivAt {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hInt : ∀ t : ℝ, IntegrableOn (gWeight r H) (Iic t)) (x : ℝ) :
    HasDerivAt (tailLo r H) (gWeight r H x) x := by
  have hcong : tailLo r H =ᶠ[𝓝 x]
      fun u => tailLo r H 0 + ∫ y in (0)..u, gWeight r H y := by
    filter_upwards with u
    have hsub := integral_Iic_sub_Iic (f := gWeight r H) (μ := volume)
      (a := 0) (b := u) (hInt 0) (hInt u)
    -- hsub : ∫ Iic u − ∫ Iic 0 = ∫ 0..u
    simp only [tailLo]
    linarith [hsub]
  have hftc : HasDerivAt (fun u => ∫ y in (0)..u, gWeight r H y) (gWeight r H x) x :=
    ((gWeight_continuous (r := r) hH).integral_hasStrictDerivAt 0 x).hasDerivAt
  have := (hasDerivAt_const x (tailLo r H 0)).add hftc
  simpa using this.congr_of_eventuallyEq hcong
/-- `e^{r₊x}` factor for the upper branch. -/
def expHi (r : ℝ) (x : ℝ) : ℝ := Real.exp (r * x)
theorem expHi_hasDerivAt (r x : ℝ) : HasDerivAt (expHi r) (r * Real.exp (r * x)) x := by
  have hlin : HasDerivAt (fun w => r * w) r x := by
    simpa using (hasDerivAt_id x).const_mul r
  have hsimpa := hlin.exp
  simp only [mul_comm] at hsimpa ⊢; exact hsimpa
/-- First derivative of `A(x) = e^{r₊x}·tailHi`.  The FTC boundary term is
`e^{r₊x}·(−g_{r₊}(x)) = −H(x)`. -/
theorem prodHi_hasDerivAt {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hInt : ∀ t : ℝ, IntegrableOn (gWeight r H) (Ioi t)) (x : ℝ) :
    HasDerivAt (fun x => expHi r x * tailHi r H x)
      (r * Real.exp (r * x) * tailHi r H x - H x) x := by
  have hd := (expHi_hasDerivAt r x).mul (tailHi_hasDerivAt hH hInt x)
  have hsimp : Real.exp (r * x) * -(gWeight r H x) = -H x := by
    unfold gWeight
    have he : Real.exp (r * x) * Real.exp (-r * x) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-H x) * he
  convert hd using 1 <;> (try rfl)
  simp only [expHi]
  rw [hsimp]; ring
/-- First derivative of `B(x) = e^{r₋x}·tailLo`.  The FTC boundary term is
`e^{r₋x}·g_{r₋}(x) = +H(x)`. -/
theorem prodLo_hasDerivAt {r : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hInt : ∀ t : ℝ, IntegrableOn (gWeight r H) (Iic t)) (x : ℝ) :
    HasDerivAt (fun x => expHi r x * tailLo r H x)
      (r * Real.exp (r * x) * tailLo r H x + H x) x := by
  have hd := (expHi_hasDerivAt r x).mul (tailLo_hasDerivAt hH hInt x)
  have hsimp : Real.exp (r * x) * gWeight r H x = H x := by
    unfold gWeight
    have he : Real.exp (r * x) * Real.exp (-r * x) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (H x) * he
  convert hd using 1 <;> (try rfl)
  simp only [expHi]
  rw [hsimp]
/-- Value of `w'(x) = (1/δ)·[ r₊ e^{r₊x} tailHi + r₋ e^{r₋x} tailLo ]`. -/
def greenConvDeriv (c lam : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  (greenDelta c lam)⁻¹ *
    (greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) * tailHi (greenRootPlus c lam) H x
      + greenRootMinus c lam * Real.exp (greenRootMinus c lam * x)
          * tailLo (greenRootMinus c lam) H x)
/-- The first derivative of `greenConv`.  The two FTC boundary terms
`∓H(x)` cancel (the kernel `Kλ` is `C⁰` at the kink). -/
theorem greenConv_hasDerivAt {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t))
    (x : ℝ) :
    HasDerivAt (greenConv c lam H) (greenConvDeriv c lam H x) x := by
  have hA := prodHi_hasDerivAt (r := greenRootPlus c lam) hH hHi x
  have hB := prodLo_hasDerivAt (r := greenRootMinus c lam) hH hLo x
  have hAB := hA.add hB
  have hscaled := hAB.const_mul (greenDelta c lam)⁻¹
  have hfun : greenConv c lam H =
      fun x => (greenDelta c lam)⁻¹ *
        (expHi (greenRootPlus c lam) x * tailHi (greenRootPlus c lam) H x
          + expHi (greenRootMinus c lam) x * tailLo (greenRootMinus c lam) H x) := rfl
  rw [hfun]
  convert hscaled using 1 <;> (try rfl)
  simp only [greenConvDeriv]; ring
/-- `w''(x) = (1/δ)·[ r₊² e^{r₊x} tailHi + r₋² e^{r₋x} tailLo + (r₋−r₊) H(x) ]`. -/
def greenConvDeriv2 (c lam : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  (greenDelta c lam)⁻¹ *
    (greenRootPlus c lam ^ 2 * Real.exp (greenRootPlus c lam * x)
        * tailHi (greenRootPlus c lam) H x
      + greenRootMinus c lam ^ 2 * Real.exp (greenRootMinus c lam * x)
          * tailLo (greenRootMinus c lam) H x
      + (greenRootMinus c lam - greenRootPlus c lam) * H x)
/-- The second derivative of `greenConv`.  Differentiating `w'` re-invokes the
product lemmas; this time the boundary terms `r₊·(−H) + r₋·(+H) = (r₋−r₊)H`
do NOT cancel — this is the `δ₀`/kink contribution. -/
theorem greenConvDeriv_hasDerivAt {H : ℝ → ℝ} (hH : Continuous H)
    (hHi : ∀ t : ℝ, IntegrableOn (gWeight (greenRootPlus c lam) H) (Ioi t))
    (hLo : ∀ t : ℝ, IntegrableOn (gWeight (greenRootMinus c lam) H) (Iic t))
    (x : ℝ) :
    HasDerivAt (greenConvDeriv c lam H) (greenConvDeriv2 c lam H x) x := by
  have hA := (prodHi_hasDerivAt (r := greenRootPlus c lam) hH hHi x).const_mul
    (greenRootPlus c lam)
  have hB := (prodLo_hasDerivAt (r := greenRootMinus c lam) hH hLo x).const_mul
    (greenRootMinus c lam)
  have hAB := hA.add hB
  have hscaled := hAB.const_mul (greenDelta c lam)⁻¹
  have hfun : greenConvDeriv c lam H =
      fun x => (greenDelta c lam)⁻¹ *
        (greenRootPlus c lam * (expHi (greenRootPlus c lam) x * tailHi (greenRootPlus c lam) H x)
          + greenRootMinus c lam
              * (expHi (greenRootMinus c lam) x * tailLo (greenRootMinus c lam) H x)) := by
    funext y; simp only [greenConvDeriv, expHi]; ring
  rw [hfun]
  convert hscaled using 1 <;> (try rfl)
  simp only [greenConvDeriv2]; ring
/-- `greenConv = Kλ ∗ H` solves `Lλ w = −H` pointwise (pure algebra of the two
characteristic-equation cancellations and the `(r₋−r₊)=−δ` kink coefficient). -/
theorem greenConv_solves (hlam : 0 < lam) {H : ℝ → ℝ}
    (x : ℝ) :
    greenConvDeriv2 c lam H x + c * greenConvDeriv c lam H x - lam * greenConv c lam H x
      = -H x := by
  have hδ : greenDelta c lam ≠ 0 := ne_of_gt (greenDelta_pos (c := c) hlam)
  have hcp : greenRootPlus c lam ^ 2 + c * greenRootPlus c lam = lam :=
    greenRootPlus_char (c := c) hlam
  have hcm : greenRootMinus c lam ^ 2 + c * greenRootMinus c lam = lam :=
    greenRootMinus_char (c := c) hlam
  have hdiff : greenRootMinus c lam - greenRootPlus c lam = -greenDelta c lam := by
    simp only [greenRootMinus, greenRootPlus]; ring
  simp only [greenConvDeriv2, greenConvDeriv, greenConv]
  -- abbreviations
  generalize tailHi (greenRootPlus c lam) H x = TH
  generalize tailLo (greenRootMinus c lam) H x = TL
  generalize Real.exp (greenRootPlus c lam * x) = EP
  generalize Real.exp (greenRootMinus c lam * x) = EM
  rw [show (greenDelta c lam)⁻¹ *
      (greenRootPlus c lam ^ 2 * EP * TH + greenRootMinus c lam ^ 2 * EM * TL
        + (greenRootMinus c lam - greenRootPlus c lam) * H x)
      + c * ((greenDelta c lam)⁻¹ *
          (greenRootPlus c lam * EP * TH + greenRootMinus c lam * EM * TL))
      - lam * ((greenDelta c lam)⁻¹ * (EP * TH + EM * TL))
      = (greenDelta c lam)⁻¹ *
          ((greenRootPlus c lam ^ 2 + c * greenRootPlus c lam - lam) * (EP * TH)
            + (greenRootMinus c lam ^ 2 + c * greenRootMinus c lam - lam) * (EM * TL)
            + (greenRootMinus c lam - greenRootPlus c lam) * H x) from by ring]
  rw [hcp, hcm, hdiff]
  have : (greenDelta c lam)⁻¹ * ((lam - lam) * (EP * TH) + (lam - lam) * (EM * TL)
      + -greenDelta c lam * H x) = -H x := by
    rw [sub_self, zero_mul, zero_mul, zero_add, zero_add]
    rw [show -greenDelta c lam * H x = -(greenDelta c lam * H x) by ring,
      mul_neg, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
  exact this
end Chemotaxis.Paper1
end
end


