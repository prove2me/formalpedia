-- Prove2me | Definitions.hex_f8.hex_94.Def_Chemotaxis_PDE_Interval_IntervalConjugateKernelMassDefect
-- name    : Chemotaxis_PDE_Interval_IntervalConjugateKernelMassDefect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:12.182548+00:00
-- url     : https://prove2.me/theorems/f8944647-a29c-5de4-9358-392b7742da04
-- title:
--   Reflected Neumann heat kernel and interior conjugate mass defect
-- statement:
--   Let $H_t(z)=(4\pi t)^{-1/2}\exp(-z^2/(4t))$ be the whole-line heat kernel for $t>0$. The reflected part of the Neumann image kernel on $[0,1]$ is defined by
--   $$
--   R_t(x,y)=\sum_{k\in\mathbb Z}H_t(x+y+2k).
--   $$
--   For $t>0$ it is nonnegative for all real $x,y$, and for every real $x$ it is continuous in $y$ on $[0,1]$. If $\eta>0$, $x\in[\eta,1-\eta]$, and $y\in[0,1]$, then $|x+y+2k|\ge\eta$ for every $k\in\mathbb Z$. The function $z\mapsto |z|H_t(z)$ is integrable on $\mathbb R$. For each real $x$, the sequence of paired cell integrals
--   $$
--   \left(\int_0^1 |x-y+2k|H_t(x-y+2k)\,dy+\int_0^1 |x+y+2k|H_t(x+y+2k)\,dy\right)_{k\in\mathbb Z}
--   $$
--   is summable. The reflected cell masses and the reflected cell first absolute moments are separately summable. The reflected mass and its first-moment estimate are given by
--   $$
--   \int_0^1 R_t(x,y)\,dy=\sum_{k\in\mathbb Z}\int_0^1 H_t(x+y+2k)\,dy,
--   $$
--   $$
--   \sum_{k\in\mathbb Z}\int_0^1 |x+y+2k|H_t(x+y+2k)\,dy\le\frac{4t}{\sqrt{4\pi t}}.
--   $$
--   For $t>0$, $\eta>0$, and $x\in[\eta,1-\eta]$, the resulting bounds are
--   $$
--   \int_0^1 R_t(x,y)\,dy\le\frac{4t}{\eta\sqrt{4\pi t}}\le\frac{2\sqrt t}{\eta}.
--   $$
--   For the full Neumann kernel $K_t$ and the conjugate kernel $\widetilde K_t$, the pointwise relation for all real $x,y$ and $t>0$, and the integrated identity for all real $x$ and $t>0$, are
--   $$
--   -\widetilde K_t(x,y)=K_t(x,y)-2R_t(x,y),\qquad -\int_0^1\widetilde K_t(x,y)\,dy-1=-2\int_0^1R_t(x,y)\,dy.
--   $$
--
--   The reflected part accounts exactly for the signed mass defect of the negative conjugate kernel. The first absolute moment controls the reflected mass on every specified interior strip.
-- source:
--   Chemotaxis/PDE/Interval/IntervalConjugateKernelMassDefect.lean, lines 23-372, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_80.Def_Chemotaxis_PDE_Interval_IntervalFullKernelInitialIBP
import Definitions.hex_d1.hex_8c.Def_Chemotaxis_PDE_Interval_IntervalSemigroupUniform
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.HeineCantor

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory Filter Topology
open scoped Topology
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
noncomputable section
/-- The reflected image half of the full Neumann image kernel. -/
def intervalNeumannReflectedKernelPart (t x y : ℝ) : ℝ :=
  ∑' k : ℤ, heatKernel t (x + y + 2 * (k : ℝ))
/-- The reflected half-kernel is nonnegative. -/
theorem reflectedKernelPart_nonneg {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 ≤ intervalNeumannReflectedKernelPart t x y := by
  rw [intervalNeumannReflectedKernelPart]
  exact tsum_nonneg (fun k => heatKernel_nonneg ht _)
/-- On an interior strip, every reflected image is separated from the origin. -/
theorem reflectedKernelPart_image_abs_ge
    {η x y : ℝ} (hη0 : 0 < η)
    (hx : x ∈ Set.Icc η (1 - η)) (hy : y ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    η ≤ |x + y + 2 * (k : ℝ)| := by
  by_cases hk : (0 : ℤ) ≤ k
  · have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hk
    have hnonneg : 0 ≤ x + y + 2 * (k : ℝ) := by linarith [hx.1, hy.1, hkr]
    rw [abs_of_nonneg hnonneg]
    linarith [hx.1, hy.1, hkr]
  · have hkneg : k ≤ (-1 : ℤ) := by omega
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
    have hnonpos : x + y + 2 * (k : ℝ) ≤ 0 := by
      linarith [hx.2, hy.2, hkr]
    rw [abs_of_nonpos hnonpos]
    linarith [hx.2, hy.2, hkr]
/-- Integrability of the first absolute moment of the whole-line heat kernel. -/
theorem heatKernel_abs_mul_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : ℝ => |z| * heatKernel t z) := by
  have hb : (0 : ℝ) < 1 / (4 * t) := by positivity
  have hfun : (fun z : ℝ => |z| * heatKernel t z) =
      fun z => 1 / Real.sqrt (4 * Real.pi * t) *
        (|z| * Real.exp (-(1 / (4 * t)) * z ^ 2)) := by
    ext z
    unfold heatKernel
    rw [show -z ^ 2 / (4 * t) = -(1 / (4 * t)) * z ^ 2 by ring]
    ring
  have habs : (fun z : ℝ =>
      1 / Real.sqrt (4 * Real.pi * t) *
        (|z| * Real.exp (-(1 / (4 * t)) * z ^ 2))) =
      fun z => 1 / Real.sqrt (4 * Real.pi * t) *
        ‖z * Real.exp (-(1 / (4 * t)) * z ^ 2)‖ := by
    ext z
    congr 1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  rw [hfun, habs]
  exact (integrable_mul_exp_neg_mul_sq hb).norm.const_mul _
/-- Cell-integral summability for the heat-kernel first absolute moment. -/
theorem summable_cell_heat_abs_moment_interval_integral {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun k : ℤ =>
      (∫ y in (0 : ℝ)..1,
        |x - y + 2 * (k : ℝ)| * heatKernel t (x - y + 2 * (k : ℝ)))
      + (∫ y in (0 : ℝ)..1,
        |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ)))) := by
  have hg := heatKernel_abs_mul_integrable ht
  have hint : IntegrableOn (fun w : ℝ => |w| * heatKernel t w)
      (⋃ k : ℤ, Set.Ioc ((x - 1) + 2 * (k : ℝ)) ((x - 1) + 2 * (k : ℝ) + 2)) := by
    rw [Chemotaxis.iUnion_Ioc_offset_eq_univ]
    exact hg.integrableOn
  exact (hasSum_integral_iUnion (fun k : ℤ => measurableSet_Ioc)
    (Chemotaxis.pairwise_disjoint_Ioc_offset (x - 1)) hint).summable.congr (fun k => by
      have hset : Set.Ioc ((x - 1) + 2 * (k : ℝ)) ((x - 1) + 2 * (k : ℝ) + 2)
          = Set.Ioc (x + 2 * (k : ℝ) - 1) (x + 2 * (k : ℝ) + 1) := by
        congr 1 <;> ring
      rw [hset]
      exact (Chemotaxis.cell_integral_eq hg x k).symm)
/-- Summability of the reflected half-kernel cell masses. -/
theorem reflectedKernelPart_integral_summable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun k : ℤ =>
      ∫ y in (0 : ℝ)..1, heatKernel t (x + y + 2 * (k : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_cell_heat_interval_integral ht x)
  · exact intervalIntegral.integral_nonneg_of_forall (by norm_num)
      (fun y => heatKernel_nonneg ht _)
  · have hleft : 0 ≤ ∫ y in (0 : ℝ)..1, heatKernel t (x - y + 2 * (k : ℝ)) :=
      intervalIntegral.integral_nonneg_of_forall (by norm_num)
        (fun y => heatKernel_nonneg ht _)
    exact le_add_of_nonneg_left hleft
/-- Summability of the reflected half-kernel first absolute moments. -/
theorem reflectedKernelPart_abs_moment_summable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun k : ℤ =>
      ∫ y in (0 : ℝ)..1,
        |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_cell_heat_abs_moment_interval_integral ht x)
  · exact intervalIntegral.integral_nonneg_of_forall (by norm_num)
      (fun y => mul_nonneg (abs_nonneg _) (heatKernel_nonneg ht _))
  · have hleft : 0 ≤ ∫ y in (0 : ℝ)..1,
        |x - y + 2 * (k : ℝ)| * heatKernel t (x - y + 2 * (k : ℝ)) :=
      intervalIntegral.integral_nonneg_of_forall (by norm_num)
        (fun y => mul_nonneg (abs_nonneg _) (heatKernel_nonneg ht _))
    exact le_add_of_nonneg_left hleft
/-- The reflected half-kernel integral is the sum of its reflected cell masses. -/
theorem reflectedKernelPart_integral_eq_tsum {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y)
      = ∑' k : ℤ, ∫ y in (0 : ℝ)..1, heatKernel t (x + y + 2 * (k : ℝ)) := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hhc : Continuous (fun w : ℝ => heatKernel t w) := by unfold heatKernel; fun_prop
  set hk : ℤ → ℝ → ℝ := fun k y => heatKernel t (x + y + 2 * (k : ℝ)) with hk_def
  have hk_nonneg : ∀ k y, 0 ≤ hk k y := fun k y => by
    rw [hk_def]
    exact heatKernel_nonneg ht _
  have hBii : ∀ k : ℤ, IntervalIntegrable (hk k) volume 0 1 := by
    intro k
    rw [hk_def]
    exact (hhc.comp (by fun_prop)).intervalIntegrable 0 1
  have hμint : ∀ k : ℤ, Integrable (hk k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp (hBii k)
  have heq : ∀ k : ℤ,
      (∫ y, ‖hk k y‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
        = ∫ y in (0 : ℝ)..1, heatKernel t (x + y + 2 * (k : ℝ)) := by
    intro k
    calc
      (∫ y, ‖hk k y‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
          = ∫ y in (0 : ℝ)..1, hk k y := by
        rw [intervalIntegral.integral_of_le h01]
        exact integral_congr_ae
          (Filter.Eventually.of_forall fun y => Real.norm_of_nonneg (hk_nonneg k y))
      _ = ∫ y in (0 : ℝ)..1, heatKernel t (x + y + 2 * (k : ℝ)) := by
        rw [hk_def]
  have hμsum : Summable
      (fun k : ℤ => ∫ y, ‖hk k y‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (reflectedKernelPart_integral_summable ht x).congr (fun k => (heq k).symm)
  have key := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (F := hk) hμint hμsum
  calc
    (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y)
        = ∫ y in (0 : ℝ)..1, ∑' k : ℤ, hk k y := by
      apply intervalIntegral.integral_congr
      intro y _
      rw [intervalNeumannReflectedKernelPart]
    _ = ∫ y, (∑' k : ℤ, hk k y) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      intervalIntegral.integral_of_le h01
    _ = ∑' k : ℤ, ∫ y, hk k y ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := key.symm
    _ = ∑' k : ℤ, ∫ y in (0 : ℝ)..1, heatKernel t (x + y + 2 * (k : ℝ)) := by
      refine tsum_congr (fun k => ?_)
      rw [← intervalIntegral.integral_of_le h01, hk_def]
/-- The reflected first absolute moment is bounded by the whole-line heat first moment. -/
theorem reflectedKernelPart_abs_moment_tsum_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∑' k : ℤ, ∫ y in (0 : ℝ)..1,
        |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ)))
      ≤ 4 * t / Real.sqrt (4 * Real.pi * t) := by
  have hB := reflectedKernelPart_abs_moment_summable ht x
  have hfull := summable_cell_heat_abs_moment_interval_integral ht x
  have hle :
      (∑' k : ℤ, ∫ y in (0 : ℝ)..1,
          |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ)))
        ≤ ∑' k : ℤ,
          ((∫ y in (0 : ℝ)..1,
              |x - y + 2 * (k : ℝ)| * heatKernel t (x - y + 2 * (k : ℝ)))
            + (∫ y in (0 : ℝ)..1,
              |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ)))) :=
    hB.tsum_mono hfull (fun k => by
      have hleft : 0 ≤ ∫ y in (0 : ℝ)..1,
          |x - y + 2 * (k : ℝ)| * heatKernel t (x - y + 2 * (k : ℝ)) :=
        intervalIntegral.integral_nonneg_of_forall (by norm_num)
          (fun y => mul_nonneg (abs_nonneg _) (heatKernel_nonneg ht _))
      exact le_add_of_nonneg_left hleft)
  calc
    (∑' k : ℤ, ∫ y in (0 : ℝ)..1,
        |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ)))
        ≤ ∑' k : ℤ,
          ((∫ y in (0 : ℝ)..1,
              |x - y + 2 * (k : ℝ)| * heatKernel t (x - y + 2 * (k : ℝ)))
            + (∫ y in (0 : ℝ)..1,
              |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ)))) := hle
    _ = ∫ w : ℝ, |w| * heatKernel t w :=
      Chemotaxis.tsum_cell_integral_eq_integral (heatKernel_abs_mul_integrable ht) x
    _ = 4 * t / Real.sqrt (4 * Real.pi * t) :=
      Chemotaxis.IntervalSemigroupUniform.heatKernel_first_abs_moment ht
/-- Interior reflected mass is controlled by the whole-line first moment divided by
the interior distance to the absorbing endpoint. -/
theorem reflectedKernelPart_integral_le_first_abs_moment_div
    {t η x : ℝ} (ht : 0 < t) (hη0 : 0 < η)
    (hx : x ∈ Set.Icc η (1 - η)) :
    (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y)
      ≤ (4 * t / Real.sqrt (4 * Real.pi * t)) / η := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hmass := reflectedKernelPart_integral_summable ht x
  have hmoment := reflectedKernelPart_abs_moment_summable ht x
  have hcell : ∀ k : ℤ,
      (∫ y in (0 : ℝ)..1, heatKernel t (x + y + 2 * (k : ℝ)))
        ≤ (1 / η) * (∫ y in (0 : ℝ)..1,
          |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ))) := by
    intro k
    have hhc : Continuous (fun w : ℝ => heatKernel t w) := by unfold heatKernel; fun_prop
    have hBii : IntervalIntegrable
        (fun y : ℝ => heatKernel t (x + y + 2 * (k : ℝ))) volume 0 1 :=
      (hhc.comp (by fun_prop)).intervalIntegrable 0 1
    have hWii : IntervalIntegrable
        (fun y : ℝ => |x + y + 2 * (k : ℝ)| *
          heatKernel t (x + y + 2 * (k : ℝ))) volume 0 1 :=
      ((continuous_abs.comp (by fun_prop)).mul (hhc.comp (by fun_prop))).intervalIntegrable 0 1
    calc
      (∫ y in (0 : ℝ)..1, heatKernel t (x + y + 2 * (k : ℝ)))
          ≤ ∫ y in (0 : ℝ)..1,
              (1 / η) * (|x + y + 2 * (k : ℝ)| *
                heatKernel t (x + y + 2 * (k : ℝ))) := by
        refine intervalIntegral.integral_mono_on h01 hBii (hWii.const_mul (1 / η))
          (fun y hy => ?_)
        have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2⟩
        have hdist := reflectedKernelPart_image_abs_ge hη0 hx hyIcc k
        have hcoeff : 1 ≤ (1 / η) * |x + y + 2 * (k : ℝ)| := by
          rw [one_div_mul_eq_div]
          exact (le_div_iff₀ hη0).mpr (by simpa using hdist)
        calc
          heatKernel t (x + y + 2 * (k : ℝ))
              = 1 * heatKernel t (x + y + 2 * (k : ℝ)) := by ring
          _ ≤ ((1 / η) * |x + y + 2 * (k : ℝ)|) *
                heatKernel t (x + y + 2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff (heatKernel_nonneg ht _)
          _ = (1 / η) * (|x + y + 2 * (k : ℝ)| *
                heatKernel t (x + y + 2 * (k : ℝ))) := by ring
      _ = (1 / η) * (∫ y in (0 : ℝ)..1,
          |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ))) := by
        rw [intervalIntegral.integral_const_mul]
  calc
    (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y)
        = ∑' k : ℤ, ∫ y in (0 : ℝ)..1, heatKernel t (x + y + 2 * (k : ℝ)) :=
      reflectedKernelPart_integral_eq_tsum ht x
    _ ≤ ∑' k : ℤ, (1 / η) * (∫ y in (0 : ℝ)..1,
          |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ))) :=
      hmass.tsum_mono (hmoment.mul_left (1 / η)) hcell
    _ = (1 / η) * (∑' k : ℤ, ∫ y in (0 : ℝ)..1,
          |x + y + 2 * (k : ℝ)| * heatKernel t (x + y + 2 * (k : ℝ))) := by
      rw [tsum_mul_left]
    _ ≤ (1 / η) * (4 * t / Real.sqrt (4 * Real.pi * t)) :=
      mul_le_mul_of_nonneg_left (reflectedKernelPart_abs_moment_tsum_le ht x) (by positivity)
    _ = (4 * t / Real.sqrt (4 * Real.pi * t)) / η := by
      rw [one_div_mul_eq_div]
/-- A square-root form of the interior reflected-mass bound. -/
theorem reflectedKernelPart_integral_le_two_sqrt_div
    {t η x : ℝ} (ht : 0 < t) (hη0 : 0 < η)
    (hx : x ∈ Set.Icc η (1 - η)) :
    (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y)
      ≤ (2 * Real.sqrt t) / η := by
  have hbase := reflectedKernelPart_integral_le_first_abs_moment_div ht hη0 hx
  have h4pit_pos : 0 < 4 * Real.pi * t := by positivity
  have hpi_ge : 4 * t ≤ 4 * Real.pi * t := by nlinarith [Real.pi_gt_three]
  have hsqrt4t : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
    have h4t_eq : (4 : ℝ) * t = (2 * Real.sqrt t) * (2 * Real.sqrt t) := by
      have := Real.mul_self_sqrt ht.le
      nlinarith
    rw [show (4 : ℝ) * t = (2 * Real.sqrt t) * (2 * Real.sqrt t) from h4t_eq,
      Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt t)]
  have hmoment_le : 4 * t / Real.sqrt (4 * Real.pi * t) ≤ 2 * Real.sqrt t := by
    rw [div_le_iff₀ (Real.sqrt_pos_of_pos h4pit_pos)]
    calc
      4 * t = 2 * Real.sqrt t * Real.sqrt (4 * t) := by
        rw [hsqrt4t]
        nlinarith [Real.mul_self_sqrt ht.le]
      _ ≤ 2 * Real.sqrt t * Real.sqrt (4 * Real.pi * t) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpi_ge) (by positivity)
  calc
    (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y)
        ≤ (4 * t / Real.sqrt (4 * Real.pi * t)) / η := hbase
    _ = (1 / η) * (4 * t / Real.sqrt (4 * Real.pi * t)) := by
      rw [one_div_mul_eq_div]
    _ ≤ (1 / η) * (2 * Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hmoment_le (by positivity)
    _ = (2 * Real.sqrt t) / η := by
      rw [one_div_mul_eq_div]
/-- Continuity in the integration variable of the reflected half-kernel. -/
theorem continuousOn_reflectedKernelPart_snd {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousOn (fun y : ℝ => intervalNeumannReflectedKernelPart t x y) (Set.Icc 0 1) := by
  have hh : Continuous (fun w : ℝ => heatKernel t w) := by unfold heatKernel; fun_prop
  have hsum : Summable (fun k : ℤ => heatKernelWindowBound t x 1 k) :=
    summable_heatKernelWindowBound ht x 1
  change ContinuousOn (fun y : ℝ => ∑' k : ℤ,
    heatKernel t (x + y + 2 * (k : ℝ))) (Set.Icc 0 1)
  refine continuousOn_tsum (fun k => (hh.comp (by fun_prop)).continuousOn) hsum
    (fun k y hy => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg ht _)]
  exact heatKernel_le_windowShift ht x 1 k
    (by
      rw [show x + y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = y by ring]
      exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
/-- Pointwise algebra: `-Ktilde = Kfull - 2 * reflectedHalf`. -/
theorem neg_conjugateKernel_eq_full_sub_two_reflected
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    -intervalNeumannConjugateKernel t x y =
      intervalNeumannFullKernel t x y - 2 * intervalNeumannReflectedKernelPart t x y := by
  have hA : Summable (fun k : ℤ => heatKernel t (x - y + 2 * (k : ℝ))) :=
    latticeGaussianSummable ht (x - y)
  have hB : Summable (fun k : ℤ => heatKernel t (x + y + 2 * (k : ℝ))) :=
    latticeGaussianSummable ht (x + y)
  rw [intervalNeumannConjugateKernel, intervalNeumannFullKernel,
    intervalNeumannReflectedKernelPart]
  rw [Summable.tsum_add hA.neg hB, Summable.tsum_add hA hB, tsum_neg]
  ring
/-- Algebraic mass-defect identity for the conjugate kernel. -/
theorem conjugateKernel_massDefect_eq_neg_two_reflectedMass
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (-(∫ y in (0 : ℝ)..1, intervalNeumannConjugateKernel t x y) - 1)
      = -2 * (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y) := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hK_int : IntervalIntegrable
      (fun y : ℝ => intervalNeumannConjugateKernel t x y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact continuousOn_conjugateKernel_snd ht x
  have hF_int : IntervalIntegrable
      (fun y : ℝ => intervalNeumannFullKernel t x y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact continuousOn_intervalNeumannFullKernel_snd ht x
  have hR_int : IntervalIntegrable
      (fun y : ℝ => intervalNeumannReflectedKernelPart t x y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact continuousOn_reflectedKernelPart_snd ht x
  have hneg :
      (∫ y in (0 : ℝ)..1, -intervalNeumannConjugateKernel t x y)
        = -(∫ y in (0 : ℝ)..1, intervalNeumannConjugateKernel t x y) := by
    rw [intervalIntegral.integral_neg]
  have hcongr :
      (∫ y in (0 : ℝ)..1, -intervalNeumannConjugateKernel t x y)
        = ∫ y in (0 : ℝ)..1,
          intervalNeumannFullKernel t x y - 2 * intervalNeumannReflectedKernelPart t x y := by
    apply intervalIntegral.integral_congr
    intro y _
    exact neg_conjugateKernel_eq_full_sub_two_reflected ht x y
  calc
    (-(∫ y in (0 : ℝ)..1, intervalNeumannConjugateKernel t x y) - 1)
        = (∫ y in (0 : ℝ)..1, -intervalNeumannConjugateKernel t x y) - 1 := by
      rw [hneg]
    _ = (∫ y in (0 : ℝ)..1,
          intervalNeumannFullKernel t x y - 2 * intervalNeumannReflectedKernelPart t x y) - 1 := by
      rw [hcongr]
    _ = (∫ y in (0 : ℝ)..1, intervalNeumannFullKernel t x y)
          - 2 * (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y) - 1 := by
      rw [intervalIntegral.integral_sub hF_int (hR_int.const_mul 2),
        intervalIntegral.integral_const_mul]
    _ = -2 * (∫ y in (0 : ℝ)..1, intervalNeumannReflectedKernelPart t x y) := by
      rw [intervalNeumannFullKernel_integral_eq_one ht x]
      ring
end
end Chemotaxis.IntervalNeumannFullKernel
end


