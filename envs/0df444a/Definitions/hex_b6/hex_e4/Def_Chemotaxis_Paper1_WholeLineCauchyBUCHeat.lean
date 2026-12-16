-- Prove2me | Definitions.hex_b6.hex_e4.Def_Chemotaxis_Paper1_WholeLineCauchyBUCHeat
-- name    : Chemotaxis_Paper1_WholeLineCauchyBUCHeat
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:54:55.646925+00:00
-- url     : https://prove2.me/theorems/b6e4f381-3727-53be-8cd9-2e70006ea011
-- title:
--   Damped heat and heat-gradient convolutions on the whole line
-- statement:
--   The collection introduces the damped Gaussian and damped spatial derivative kernels and their convolution operators on $\mathrm{BUC}(\mathbb R)$. Writing $H_t(x)=(4\pi t)^{-1/2}\exp(-x^2/(4t))$ for the whole-line heat kernel, the positive-time operators are
--   $$
--   S_tu=(e^{-t}H_t)*u,\qquad G_tu=(e^{-t}\partial_x H_t)*u,\qquad t>0.
--   $$
--   For each $t>0$, both kernels are continuous and integrable on $\mathbb R$, with absolute integrals $e^{-t}$ and $e^{-t}2/\sqrt{4\pi t}$, respectively. For every $u\in\mathrm{BUC}(\mathbb R)$ and $x\in\mathbb R$, evaluation at $x$ agrees with the corresponding scalar whole-line convolution. For all $t>0$ and $u,w\in\mathrm{BUC}(\mathbb R)$, the auxiliary supremum-distance estimates are
--   $$
--   \|S_tu-S_tw\|_\infty\le e^{-t}\|u-w\|_\infty,\qquad
--   \|G_tu-G_tw\|_\infty\le e^{-t}\frac{2}{\sqrt{4\pi t}}\|u-w\|_\infty.
--   $$
--
--   These operators provide the positive-time linear heat evolution and the differentiated convolution used in the divergence-form Duhamel term for the whole-line Cauchy problem. Their kernel masses give the respective supremum-norm bounds and identify the $t^{-1/2}$ factor in the gradient estimate.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyBUCHeat.lean, lines 16-135, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_10.hex_f5.Def_Chemotaxis_Paper1_WholeLineCauchyBUCConvolution
import Definitions.hex_35.hex_f0.Def_Chemotaxis_Paper1_WholeLineCauchyDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
def wholeLineModifiedHeatKernel (t z : ℝ) : ℝ :=
  Real.exp (-t) * heatKernel t z
def wholeLineModifiedHeatGradientKernel (t z : ℝ) : ℝ :=
  Real.exp (-t) * deriv (fun w : ℝ => heatKernel t w) z
theorem wholeLineModifiedHeatKernel_continuous
    {t : ℝ} (ht : 0 < t) :
    Continuous (wholeLineModifiedHeatKernel t) := by
  have _ := ht
  unfold wholeLineModifiedHeatKernel heatKernel
  fun_prop
theorem wholeLineModifiedHeatGradientKernel_continuous
    {t : ℝ} (ht : 0 < t) :
    Continuous (wholeLineModifiedHeatGradientKernel t) := by
  have heq : wholeLineModifiedHeatGradientKernel t = fun z : ℝ =>
      Real.exp (-t) * (-(z / (2 * t)) * heatKernel t z) := by
    funext z
    rw [wholeLineModifiedHeatGradientKernel, deriv_heatKernel ht z]
  rw [heq]
  unfold heatKernel
  fun_prop
theorem wholeLineModifiedHeatKernel_integrable
    {t : ℝ} (ht : 0 < t) :
    Integrable (wholeLineModifiedHeatKernel t) := by
  exact (heatKernel_integrable ht).const_mul (Real.exp (-t))
theorem wholeLineModifiedHeatGradientKernel_integrable
    {t : ℝ} (ht : 0 < t) :
    Integrable (wholeLineModifiedHeatGradientKernel t) := by
  exact (heatKernel_deriv_integrable ht).const_mul (Real.exp (-t))
theorem wholeLineModifiedHeatKernel_integral_abs
    {t : ℝ} (ht : 0 < t) :
    (∫ z : ℝ, |wholeLineModifiedHeatKernel t z|) = Real.exp (-t) := by
  simp only [wholeLineModifiedHeatKernel, abs_mul,
    abs_of_nonneg (Real.exp_nonneg _)]
  rw [integral_const_mul, heatKernel_integral_abs_eq_one ht, mul_one]
theorem wholeLineModifiedHeatGradientKernel_integral_abs
    {t : ℝ} (ht : 0 < t) :
    (∫ z : ℝ, |wholeLineModifiedHeatGradientKernel t z|) =
      Real.exp (-t) * (2 / Real.sqrt (4 * Real.pi * t)) := by
  exact modifiedHeatKernel_deriv_abs_integral ht
theorem kernelConvVal_wholeLineModifiedHeatKernel_eq
    {t : ℝ} (ht : 0 < t) (u : WholeLineBUC) (x : ℝ) :
    kernelConvVal (wholeLineModifiedHeatKernel t) u.1 x =
      wholeLineCauchyHeatOp t (u.1 : ℝ → ℝ) x := by
  have _ := ht
  unfold kernelConvVal wholeLineModifiedHeatKernel wholeLineCauchyHeatOp
    modifiedSemigroup
  rw [show (fun y : ℝ =>
      Real.exp (-t) * heatKernel t (x - y) * u.1 y) =
      fun y : ℝ => Real.exp (-t) *
        (heatKernel t (x - y) * u.1 y) by
    funext y
    ring]
  rw [integral_const_mul]
  rfl
theorem kernelConvVal_wholeLineModifiedHeatGradientKernel_eq
    {t : ℝ} (ht : 0 < t) (u : WholeLineBUC) (x : ℝ) :
    kernelConvVal (wholeLineModifiedHeatGradientKernel t) u.1 x =
      wholeLineCauchyHeatGradOp t (u.1 : ℝ → ℝ) x := by
  have _ := ht
  unfold kernelConvVal wholeLineModifiedHeatGradientKernel
    wholeLineCauchyHeatGradOp
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change Real.exp (-t) * deriv (fun w : ℝ => heatKernel t w) (x - y) * u.1 y =
      Real.exp (-t) * (deriv (fun z : ℝ => heatKernel t (z - y)) x * u.1 y)
    rw [deriv_heatKernel_translated_left_global]
    ring
/-- Positive-time modified heat flow as a BUC element. -/
def wholeLineCauchyHeatBUC
    (t : ℝ) (ht : 0 < t) (u : WholeLineBUC) : WholeLineBUC :=
  kernelConvBUC (wholeLineModifiedHeatKernel_continuous ht)
    (wholeLineModifiedHeatKernel_integrable ht) u
/-- Positive-time Gaussian gradient operator as a BUC element. -/
def wholeLineCauchyHeatGradientBUC
    (t : ℝ) (ht : 0 < t) (u : WholeLineBUC) : WholeLineBUC :=
  kernelConvBUC (wholeLineModifiedHeatGradientKernel_continuous ht)
    (wholeLineModifiedHeatGradientKernel_integrable ht) u
@[simp] theorem wholeLineCauchyHeatBUC_apply
    (t : ℝ) (ht : 0 < t) (u : WholeLineBUC) (x : ℝ) :
    (wholeLineCauchyHeatBUC t ht u).1 x =
      wholeLineCauchyHeatOp t (u.1 : ℝ → ℝ) x := by
  exact kernelConvVal_wholeLineModifiedHeatKernel_eq ht u x
@[simp] theorem wholeLineCauchyHeatGradientBUC_apply
    (t : ℝ) (ht : 0 < t) (u : WholeLineBUC) (x : ℝ) :
    (wholeLineCauchyHeatGradientBUC t ht u).1 x =
      wholeLineCauchyHeatGradOp t (u.1 : ℝ → ℝ) x := by
  exact kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht u x
theorem wholeLineCauchyHeatBUC_dist_le
    {t : ℝ} (ht : 0 < t) (u w : WholeLineBUC) :
    dist (wholeLineCauchyHeatBUC t ht u)
        (wholeLineCauchyHeatBUC t ht w) ≤
      Real.exp (-t) * dist u w := by
  simpa [wholeLineCauchyHeatBUC,
    wholeLineModifiedHeatKernel_integral_abs ht] using
    kernelConvBUC_dist_le (wholeLineModifiedHeatKernel_continuous ht)
      (wholeLineModifiedHeatKernel_integrable ht) u w
theorem wholeLineCauchyHeatGradientBUC_dist_le
    {t : ℝ} (ht : 0 < t) (u w : WholeLineBUC) :
    dist (wholeLineCauchyHeatGradientBUC t ht u)
        (wholeLineCauchyHeatGradientBUC t ht w) ≤
      (Real.exp (-t) * (2 / Real.sqrt (4 * Real.pi * t))) * dist u w := by
  simpa [wholeLineCauchyHeatGradientBUC,
    wholeLineModifiedHeatGradientKernel_integral_abs ht] using
    kernelConvBUC_dist_le (wholeLineModifiedHeatGradientKernel_continuous ht)
      (wholeLineModifiedHeatGradientKernel_integrable ht) u w
end Chemotaxis.Paper1
end
end


