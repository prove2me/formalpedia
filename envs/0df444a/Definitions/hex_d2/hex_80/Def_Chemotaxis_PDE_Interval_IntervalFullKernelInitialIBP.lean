-- Prove2me | Definitions.hex_d2.hex_80.Def_Chemotaxis_PDE_Interval_IntervalFullKernelInitialIBP
-- name    : Chemotaxis_PDE_Interval_IntervalFullKernelInitialIBP
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:06:37.806601+00:00
-- url     : https://prove2.me/theorems/d28002a8-ef84-5913-884d-27baaa0fe323
-- title:
--   Conjugate kernel for the unit interval
-- statement:
--   Let $G(t,z)$ denote the whole-line heat kernel and let $K(t,x,y)$ denote the full Neumann image kernel on $[0,1]$. The conjugate kernel is defined for real $t$, $x$, and $y$ by
--   $$
--   \widetilde K(t,x,y)=\sum_{k\in\mathbb Z}\bigl[-G(t,x-y+2k)+G(t,x+y+2k)\bigr].
--   $$
--   The auxiliary facts are that $\widetilde K(t,x,0)=0$ for all real $t$ and $x$, and that for every $t>0$ and $x,y\in\mathbb R$ the lattice is summable, $|\widetilde K(t,x,y)|\le K(t,x,y)$, and $\partial_y\widetilde K(t,x,y)=\partial_xK(t,x,y)$. For every $t>0$ and $x\in\mathbb R$, the map $y\mapsto\widetilde K(t,x,y)$ is continuous on $[0,1]$ and satisfies $\int_0^1|\widetilde K(t,x,y)|\,dy\le1$.
--
--   The derivative identity transfers spatial differentiation of the Neumann kernel to differentiation in the integration variable. The value at $y=0$ eliminates the boundary term there, while the absolute mass bound controls the conjugate-kernel integral.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullKernelInitialIBP.lean, lines 29-169, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f2.hex_3f.Def_Chemotaxis_PDE_Interval_IntervalFullKernelGradientLinfty
import Definitions.hex_dc.hex_f7.Def_Chemotaxis_PDE_Interval_IntervalFullKernelMass
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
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
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
/-- The **conjugate kernel** `K̃(t,x,y) = ∑ₖ(−heat(x−y+2k)+heat(x+y+2k))`.
Its `y`-derivative is `∂ₓK_full`, and it vanishes at `y=0`. -/
noncomputable def intervalNeumannConjugateKernel (t x y : ℝ) : ℝ :=
  ∑' k : ℤ, (-heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ)))
/-- Summability of the conjugate-kernel lattice. -/
theorem conjugateKernel_summable {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Summable (fun k : ℤ =>
      -heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ))) :=
  (latticeGaussianSummable ht (x - y)).neg.add (latticeGaussianSummable ht (x + y))
/-- **Boundary cancellation: `K̃(t,x,0) = 0`.**  At `y = 0` the reflected and
direct lattice points coincide, so the signed terms cancel.  This kills the
`y = 0` boundary term in the IBP. -/
theorem conjugateKernel_at_zero {t : ℝ} (x : ℝ) :
    intervalNeumannConjugateKernel t x 0 = 0 := by
  rw [intervalNeumannConjugateKernel]
  rw [show (fun k : ℤ =>
      -heatKernel t (x - 0 + 2 * (k : ℝ)) + heatKernel t (x + 0 + 2 * (k : ℝ)))
      = fun _ : ℤ => (0 : ℝ) from by
    funext k; rw [sub_zero, add_zero]; ring]
  exact tsum_zero
/-- **Pointwise domination `|K̃| ≤ K_full`.**  Each signed term
`|−heat(x−y+2k)+heat(x+y+2k)|` is `≤ heat(x−y+2k)+heat(x+y+2k)` (triangle,
heat `≥ 0`); summing gives `|K̃| ≤ K_full`. -/
theorem abs_conjugateKernel_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    |intervalNeumannConjugateKernel t x y| ≤ intervalNeumannFullKernel t x y := by
  rw [intervalNeumannConjugateKernel, intervalNeumannFullKernel]
  have hsumA := conjugateKernel_summable ht x y
  have hsumB : Summable (fun k : ℤ =>
      heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ))) :=
    (latticeGaussianSummable ht (x - y)).add (latticeGaussianSummable ht (x + y))
  calc |∑' k : ℤ, (-heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ)))|
      ≤ ∑' k : ℤ, |(-heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ)))| := by
        simpa [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k : ℤ =>
            -heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ)))
            (by simpa [Real.norm_eq_abs] using hsumA.abs)
    _ ≤ ∑' k : ℤ, (heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ))) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hsumA.abs hsumB
        have h1 := heatKernel_nonneg ht (x - y + 2 * (k : ℝ))
        have h2 := heatKernel_nonneg ht (x + y + 2 * (k : ℝ))
        rw [abs_le]
        constructor <;> linarith [abs_nonneg (-heatKernel t (x - y + 2 * (k : ℝ))
          + heatKernel t (x + y + 2 * (k : ℝ)))]
/-- Continuity of `y ↦ K̃(t,x,y)` on `[0,1]` (same `2·heatKernelWindowBound`
majorant as `K_full`; the signs do not affect the bound). -/
theorem continuousOn_conjugateKernel_snd {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousOn (fun y : ℝ => intervalNeumannConjugateKernel t x y) (Set.Icc 0 1) := by
  have hh : Continuous (fun w : ℝ => heatKernel t w) := by unfold heatKernel; fun_prop
  have hsum : Summable (fun k : ℤ => 2 * heatKernelWindowBound t x 1 k) :=
    (summable_heatKernelWindowBound ht x 1).mul_left 2
  change ContinuousOn (fun y : ℝ => ∑' k : ℤ,
    (-heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ)))) (Set.Icc 0 1)
  refine continuousOn_tsum
    (fun k => (((hh.comp (by fun_prop)).neg).add (hh.comp (by fun_prop))).continuousOn) hsum
    (fun k y hy => ?_)
  have h1 : heatKernel t (x - y + 2 * (k : ℝ)) ≤ heatKernelWindowBound t x 1 k :=
    heatKernel_le_windowShift ht x 1 k
      (by rw [show x - y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = -y by ring, abs_neg]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have h2 : heatKernel t (x + y + 2 * (k : ℝ)) ≤ heatKernelWindowBound t x 1 k :=
    heatKernel_le_windowShift ht x 1 k
      (by rw [show x + y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = y by ring]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [Real.norm_eq_abs]
  have hA := heatKernel_nonneg ht (x - y + 2 * (k : ℝ))
  have hB := heatKernel_nonneg ht (x + y + 2 * (k : ℝ))
  rw [abs_le]
  constructor <;> linarith [h1, h2]
/-- **Uniform `L¹` mass bound `∫₀¹ |K̃(t,x,·)| ≤ 1`.**  From the pointwise
`|K̃| ≤ K_full` and mass conservation `∫₀¹ K_full = 1`. -/
theorem conjugateKernel_L1_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y in (0 : ℝ)..1, |intervalNeumannConjugateKernel t x y|) ≤ 1 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hKfull_int : IntervalIntegrable
      (fun y : ℝ => intervalNeumannFullKernel t x y) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact continuousOn_intervalNeumannFullKernel_snd ht x
  have hKtilde_int : IntervalIntegrable
      (fun y : ℝ => |intervalNeumannConjugateKernel t x y|) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact (continuousOn_conjugateKernel_snd ht x).abs
  calc (∫ y in (0 : ℝ)..1, |intervalNeumannConjugateKernel t x y|)
      ≤ ∫ y in (0 : ℝ)..1, intervalNeumannFullKernel t x y :=
        intervalIntegral.integral_mono_on h01 hKtilde_int hKfull_int
          (fun y _ => abs_conjugateKernel_le ht x y)
    _ = 1 := intervalNeumannFullKernel_integral_eq_one ht x
/-- **`∂_y K̃ = ∂ₓ K_full`.**  The conjugate kernel's `y`-derivative is the full
kernel's `x`-derivative (the identity powering the IBP).  `K̃` splits into the
reflected (`−∑ₖ heat(x−y+2k)`) and direct (`∑ₖ heat(x+y+2k)`) lattice families;
the direct family differentiates by `hasDerivAt_heatKernel_lattice_tsum` (6.3),
the reflected one by the same composed with `y ↦ −y`. -/
theorem hasDerivAt_conjugateKernel_snd {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun y : ℝ => intervalNeumannConjugateKernel t x y)
      ((∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x - y + 2 * (k : ℝ)))
        + (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x + y + 2 * (k : ℝ)))) y := by
  -- direct family: 6.3 with shift `b = x`, point `y`, after `add_comm` in the arg.
  have hDir : HasDerivAt (fun y' : ℝ => ∑' k : ℤ, heatKernel t (x + y' + 2 * (k : ℝ)))
      (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x + y + 2 * (k : ℝ))) y := by
    have hfeq : (fun y' : ℝ => ∑' k : ℤ, heatKernel t (x + y' + 2 * (k : ℝ)))
        = fun w : ℝ => ∑' k : ℤ, heatKernel t (w + x + 2 * (k : ℝ)) := by
      funext y'; refine tsum_congr (fun k => ?_); congr 1; ring
    have hdeq : (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x + y + 2 * (k : ℝ)))
        = ∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (y + x + 2 * (k : ℝ)) := by
      refine tsum_congr (fun k => ?_); congr 1; ring
    rw [hfeq, hdeq]
    exact hasDerivAt_heatKernel_lattice_tsum ht x y
  -- reflected family: 6.3 (at `-y`) composed with `y' ↦ -y'`.
  have hRefl : HasDerivAt (fun y' : ℝ => ∑' k : ℤ, heatKernel t (x - y' + 2 * (k : ℝ)))
      (-(∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x - y + 2 * (k : ℝ)))) y := by
    have h := hasDerivAt_heatKernel_lattice_tsum ht x (-y)
    have hneg : HasDerivAt (fun y' : ℝ => -y') (-1) y := by (have hsimpa := (hasDerivAt_id y).neg;
                                                             exact hsimpa)
    have hcomp := h.comp y hneg
    have hfeq : (fun y' : ℝ => ∑' k : ℤ, heatKernel t (x - y' + 2 * (k : ℝ)))
        = (fun w : ℝ => ∑' k : ℤ, heatKernel t (w + x + 2 * (k : ℝ))) ∘ fun y' : ℝ => -y' := by
      funext y'; simp only [Function.comp]; refine tsum_congr (fun k => ?_); congr 1; ring
    have hdeq : -(∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (x - y + 2 * (k : ℝ)))
        = (∑' k : ℤ, deriv (fun u : ℝ => heatKernel t u) (-y + x + 2 * (k : ℝ))) * (-1) := by
      rw [mul_neg_one]; congr 1; refine tsum_congr (fun k => ?_); congr 1; ring
    rw [hfeq, hdeq]
    exact hcomp
  -- assemble: K̃ = −(reflected) + (direct).
  have hfun : (fun y : ℝ => intervalNeumannConjugateKernel t x y)
      = fun y : ℝ => -(∑' k : ℤ, heatKernel t (x - y + 2 * (k : ℝ)))
          + (∑' k : ℤ, heatKernel t (x + y + 2 * (k : ℝ))) := by
    funext y'
    rw [intervalNeumannConjugateKernel,
      Summable.tsum_add (latticeGaussianSummable ht (x - y')).neg (latticeGaussianSummable ht (x
        + y')),
      tsum_neg]
  rw [hfun]
  convert (hRefl.neg).add hDir using 1 <;> (try rfl)
  rw [neg_neg]
end Chemotaxis.IntervalNeumannFullKernel
end


