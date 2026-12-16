-- Prove2me | Definitions.hex_f2.hex_3f.Def_Chemotaxis_PDE_Interval_IntervalFullKernelGradientLinfty
-- name    : Chemotaxis_PDE_Interval_IntervalFullKernelGradientLinfty
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:17.259868+00:00
-- url     : https://prove2.me/theorems/f23f3ec0-1bb7-581f-9f56-0bb9e7297332
-- title:
--   Gaussian window majorants and the full Neumann gradient estimate
-- statement:
--   Let $H_t$ be the heat kernel on $\mathbb R$ and let $A(t)$ be the prefactor in its pointwise Gaussian derivative bound. For $t>0$, $x,r\in\mathbb R$, and $k\in\mathbb Z$, the derivative and kernel window majorants are defined by
--   $$
--   M_r(t,x,k)=A(t)\exp\!\left(\frac{r^2}{8t}-\frac{(x+2k)^2}{16t}\right),\qquad N_r(t,x,k)=\frac{1}{\sqrt{4\pi t}}\exp\!\left(\frac{r^2}{4t}-\frac{(x+2k)^2}{8t}\right).
--   $$
--   The unit-window derivative majorant is $M_1$. Both sequences are summable over $k$. Whenever $|w-(x+2k)|\le r$, one has $|H_t'(w)|\le M_r(t,x,k)$ and $H_t(w)\le N_r(t,x,k)$.
--
--   The auxiliary facts include summability of the paired direct and reflected gradient masses on $[0,1]$ and continuity of $H_t'$ on $\mathbb R$. For each fixed $x\in\mathbb R$, the full Neumann kernel $K(t,x,y)$ and its first spatial derivative $\partial_xK(t,x,y)$ are continuous in $y$ on $[0,1]$, and the derivative is integrable there. For $|z-x|\le1$ and $y\in[0,1]$, one has $|\partial_zK(t,z,y)|\le2\sum_{k\in\mathbb Z}M_2(t,x,k)$. The integral bound is
--   $$
--   \int_0^1|\partial_xK(t,x,y)|\,dy\le\frac{1}{\sqrt{\pi t}}.
--   $$
--   If $|f|\le C_f$ and the propagator derivative is represented by the integral of the differentiated kernel against $f$, then it satisfies the gradient bound below. For bounded measurable $f$ with this pointwise bound, the representation itself holds at every $x\in\mathbb R$, so no separate representation hypothesis is needed.
--   $$
--   (S_t f)'(x)=\int_0^1\partial_xK(t,x,y)f(y)\,dy,\qquad |(S_t f)'(x)|\le\frac{C_f}{\sqrt{\pi t}}.
--   $$
--
--   The window majorants control the direct and reflected lattice series locally uniformly. The kernel derivative mass then gives the pointwise $L^\infty$-to-$L^\infty$ gradient estimate for the full Neumann propagator.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullKernelGradientLinfty.lean, lines 26-509, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_79.hex_ce.Def_Chemotaxis_PDE_Interval_IntervalFullKernelGradientTiling
import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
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
/-- **Step 6.5b-1: cell-integral summability.**  The reflected+direct `[0,1]`
heat-gradient `L¹` masses are summable over the lattice.  Each pair equals the
mass over one period-`2` cell (`cell_integral_eq`), and the cell masses of the
integrable `|∂heat|` sum (countable additivity, `hasSum_integral_iUnion`). -/
theorem summable_cell_heatGrad_interval_integral {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun k : ℤ =>
        (∫ y in (0 : ℝ)..1, |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|)
          + (∫ y in (0 : ℝ)..1, |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|)) := by
  have hg : Integrable (fun w : ℝ => |deriv (fun z : ℝ => heatKernel t z) w|) :=
    heatKernel_deriv_abs_integrable ht
  have hint : IntegrableOn (fun w : ℝ => |deriv (fun z : ℝ => heatKernel t z) w|)
      (⋃ k : ℤ, Set.Ioc ((x - 1) + 2 * (k : ℝ)) ((x - 1) + 2 * (k : ℝ) + 2)) := by
    rw [Chemotaxis.iUnion_Ioc_offset_eq_univ]
    exact hg.integrableOn
  have hsum := (hasSum_integral_iUnion (fun k : ℤ => measurableSet_Ioc)
    (Chemotaxis.pairwise_disjoint_Ioc_offset (x - 1)) hint).summable
  refine hsum.congr (fun k => ?_)
  have hset : Set.Ioc ((x - 1) + 2 * (k : ℝ)) ((x - 1) + 2 * (k : ℝ) + 2)
      = Set.Ioc (x + 2 * (k : ℝ) - 1) (x + 2 * (k : ℝ) + 1) := by
    congr 1 <;> ring
  rw [hset]
  exact (Chemotaxis.cell_integral_eq hg x k).symm
/-- Uniform majorant constant for the lattice gradient over a unit shift around
`x + 2k` (the lattice point seen as `y` ranges over a unit window). -/
noncomputable def heatGradUnitBound (t x : ℝ) (k : ℤ) : ℝ :=
  heatGradPointwiseBound t * Real.exp (1 / (4 * (2 * t)))
    * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t)))
/-- The unit-window majorant is summable over the lattice (`latticeExpSummable (4t)`). -/
theorem summable_heatGradUnitBound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (fun k : ℤ => heatGradUnitBound t x k) := by
  have h4t : (0 : ℝ) < 4 * t := by linarith
  exact (latticeExpSummable h4t x).mul_left _
/-- **Uniform gradient bound over a unit window.**  Whenever the lattice argument
`w` lies within distance `1` of the centre `x + 2k`, the heat-gradient is bounded
by the summable constant `heatGradUnitBound t x k`.  Pointwise bound
`abs_deriv_heatKernel_le` + Young `(A+B)² ≥ ½A² − B²` (`B = w − (x+2k)`, `|B| ≤ 1`).
This is the uniform majorant feeding `continuousOn_tsum` on `[0,1]`. -/
theorem abs_deriv_heatKernel_le_unitShift {t : ℝ} (ht : 0 < t) (x : ℝ) (k : ℤ)
    {w : ℝ} (hw : |w - (x + 2 * (k : ℝ))| ≤ 1) :
    |deriv (fun z : ℝ => heatKernel t z) w| ≤ heatGradUnitBound t x k := by
  refine (abs_deriv_heatKernel_le ht w).trans ?_
  rw [heatGradUnitBound]
  have hP : (1 / 2) * (x + 2 * (k : ℝ)) ^ 2 - 1 ≤ w ^ 2 := by
    have hB : (w - (x + 2 * (k : ℝ))) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hw, abs_nonneg (w - (x + 2 * (k : ℝ)))]
    nlinarith [sq_nonneg (2 * w - (x + 2 * (k : ℝ))), hB]
  have hexp : Real.exp (-w ^ 2 / (4 * (2 * t)))
      ≤ Real.exp (1 / (4 * (2 * t))) * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htne : t ≠ 0 := ne_of_gt ht
    have e1 : -w ^ 2 / (4 * (2 * t)) = (-2 * w ^ 2) / (4 * (4 * t)) := by
      field_simp
      ring
    have e2 : 1 / (4 * (2 * t)) + -(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t))
        = (2 - (x + 2 * (k : ℝ)) ^ 2) / (4 * (4 * t)) := by
      field_simp
      ring
    rw [e1, e2]
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * (4 * t))).mpr
    nlinarith [hP]
  calc heatGradPointwiseBound t * Real.exp (-w ^ 2 / (4 * (2 * t)))
      ≤ heatGradPointwiseBound t * (Real.exp (1 / (4 * (2 * t)))
          * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t)))) :=
        mul_le_mul_of_nonneg_left hexp (by unfold heatGradPointwiseBound; positivity)
    _ = heatGradPointwiseBound t * Real.exp (1 / (4 * (2 * t)))
          * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t))) := by ring
/-- Radius-`r` window majorant (generalises `heatGradUnitBound` to a window of
half-width `r`): the `B² ≤ r²` Young slack yields the `exp(r²/8t)` factor. -/
noncomputable def heatGradWindowBound (t x r : ℝ) (k : ℤ) : ℝ :=
  heatGradPointwiseBound t * Real.exp (r ^ 2 / (4 * (2 * t)))
    * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t)))
theorem summable_heatGradWindowBound {t : ℝ} (ht : 0 < t) (x r : ℝ) :
    Summable (fun k : ℤ => heatGradWindowBound t x r k) := by
  have h4t : (0 : ℝ) < 4 * t := by linarith
  exact (latticeExpSummable h4t x).mul_left _
/-- **Radius-`r` uniform gradient bound.**  Whenever the lattice argument `w` is
within distance `r` of the centre `x + 2k`, `|∂heat w| ≤ heatGradWindowBound t x r k`.
(Same Young estimate as the unit version, with `|B| ≤ r`.) -/
theorem abs_deriv_heatKernel_le_windowShift {t : ℝ} (ht : 0 < t) (x r : ℝ) (k : ℤ)
    {w : ℝ} (hw : |w - (x + 2 * (k : ℝ))| ≤ r) :
    |deriv (fun z : ℝ => heatKernel t z) w| ≤ heatGradWindowBound t x r k := by
  refine (abs_deriv_heatKernel_le ht w).trans ?_
  rw [heatGradWindowBound]
  have hr : 0 ≤ r := le_trans (abs_nonneg _) hw
  have hP : (1 / 2) * (x + 2 * (k : ℝ)) ^ 2 - r ^ 2 ≤ w ^ 2 := by
    have hB : (w - (x + 2 * (k : ℝ))) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; nlinarith [hw, abs_nonneg (w - (x + 2 * (k : ℝ)))]
    nlinarith [sq_nonneg (2 * w - (x + 2 * (k : ℝ))), hB]
  have hexp : Real.exp (-w ^ 2 / (4 * (2 * t)))
      ≤ Real.exp (r ^ 2 / (4 * (2 * t))) * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htne : t ≠ 0 := ne_of_gt ht
    have e1 : -w ^ 2 / (4 * (2 * t)) = (-2 * w ^ 2) / (4 * (4 * t)) := by
      field_simp
      ring
    have e2 : r ^ 2 / (4 * (2 * t)) + -(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t))
        = (2 * r ^ 2 - (x + 2 * (k : ℝ)) ^ 2) / (4 * (4 * t)) := by
      field_simp
      ring
    rw [e1, e2]
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * (4 * t))).mpr
    nlinarith [hP]
  calc heatGradPointwiseBound t * Real.exp (-w ^ 2 / (4 * (2 * t)))
      ≤ heatGradPointwiseBound t * (Real.exp (r ^ 2 / (4 * (2 * t)))
          * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t)))) :=
        mul_le_mul_of_nonneg_left hexp (by unfold heatGradPointwiseBound; positivity)
    _ = heatGradPointwiseBound t * Real.exp (r ^ 2 / (4 * (2 * t)))
          * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (4 * t))) := by ring
/-- Radius-`r` window majorant for the heat kernel itself (no linear factor). -/
noncomputable def heatKernelWindowBound (t x r : ℝ) (k : ℤ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (r ^ 2 / (4 * t))
    * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (2 * t)))
theorem summable_heatKernelWindowBound {t : ℝ} (ht : 0 < t) (x r : ℝ) :
    Summable (fun k : ℤ => heatKernelWindowBound t x r k) := by
  have h2t : (0 : ℝ) < 2 * t := by linarith
  exact (latticeExpSummable h2t x).mul_left _
/-- **Radius-`r` uniform heat-kernel bound.**  Whenever `|w − (x+2k)| ≤ r`,
`heatKernel t w ≤ heatKernelWindowBound t x r k` (Young `w² ≥ ½(x+2k)² − r²`). -/
theorem heatKernel_le_windowShift {t : ℝ} (ht : 0 < t) (x r : ℝ) (k : ℤ)
    {w : ℝ} (hw : |w - (x + 2 * (k : ℝ))| ≤ r) :
    heatKernel t w ≤ heatKernelWindowBound t x r k := by
  unfold heatKernel heatKernelWindowBound
  have hP : (1 / 2) * (x + 2 * (k : ℝ)) ^ 2 - r ^ 2 ≤ w ^ 2 := by
    have hB : (w - (x + 2 * (k : ℝ))) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; nlinarith [hw, abs_nonneg (w - (x + 2 * (k : ℝ)))]
    nlinarith [sq_nonneg (2 * w - (x + 2 * (k : ℝ))), hB]
  have hexp : Real.exp (-w ^ 2 / (4 * t))
      ≤ Real.exp (r ^ 2 / (4 * t)) * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htne : t ≠ 0 := ne_of_gt ht
    have e1 : -w ^ 2 / (4 * t) = (-2 * w ^ 2) / (4 * (2 * t)) := by
      field_simp
    have e2 : r ^ 2 / (4 * t) + -(x + 2 * (k : ℝ)) ^ 2 / (4 * (2 * t))
        = (2 * r ^ 2 - (x + 2 * (k : ℝ)) ^ 2) / (4 * (2 * t)) := by
      field_simp; ring
    rw [e1, e2]
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * (2 * t))).mpr
    nlinarith [hP]
  have h0 : (0 : ℝ) ≤ 1 / Real.sqrt (4 * Real.pi * t) := by positivity
  calc 1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-w ^ 2 / (4 * t))
      ≤ 1 / Real.sqrt (4 * Real.pi * t)
          * (Real.exp (r ^ 2 / (4 * t)) * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (2 * t)))) :=
        mul_le_mul_of_nonneg_left hexp h0
    _ = 1 / Real.sqrt (4 * Real.pi * t) * Real.exp (r ^ 2 / (4 * t))
          * Real.exp (-(x + 2 * (k : ℝ)) ^ 2 / (4 * (2 * t))) := by ring
/-- **Continuity of `y ↦ K_full(t,z,y)` on `[0,1]`.**  Each lattice term is
continuous; the uniform majorant on `[0,1]` is `2·heatKernelWindowBound t z 1`. -/
theorem continuousOn_intervalNeumannFullKernel_snd {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ContinuousOn (fun y : ℝ => intervalNeumannFullKernel t z y) (Set.Icc 0 1) := by
  have hh : Continuous (fun w : ℝ => heatKernel t w) := by unfold heatKernel; fun_prop
  have hsum : Summable (fun k : ℤ => 2 * heatKernelWindowBound t z 1 k) :=
    (summable_heatKernelWindowBound ht z 1).mul_left 2
  change ContinuousOn (fun y : ℝ => ∑' k : ℤ,
    (heatKernel t (z - y + 2 * (k : ℝ)) + heatKernel t (z + y + 2 * (k : ℝ)))) (Set.Icc 0 1)
  refine continuousOn_tsum
    (fun k => ((hh.comp (by fun_prop)).add (hh.comp (by fun_prop))).continuousOn) hsum
    (fun k y hy => ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (heatKernel_nonneg ht _) (heatKernel_nonneg ht _))]
  have h1 : heatKernel t (z - y + 2 * (k : ℝ)) ≤ heatKernelWindowBound t z 1 k :=
    heatKernel_le_windowShift ht z 1 k
      (by rw [show z - y + 2 * (k : ℝ) - (z + 2 * (k : ℝ)) = -y by ring, abs_neg]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have h2 : heatKernel t (z + y + 2 * (k : ℝ)) ≤ heatKernelWindowBound t z 1 k :=
    heatKernel_le_windowShift ht z 1 k
      (by rw [show z + y + 2 * (k : ℝ) - (z + 2 * (k : ℝ)) = y by ring]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  linarith [h1, h2]
/-- The heat-kernel spatial derivative `w ↦ ∂heat w` is continuous. -/
theorem continuous_deriv_heatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (fun w : ℝ => deriv (fun z : ℝ => heatKernel t z) w) := by
  have heq : (fun w : ℝ => deriv (fun z : ℝ => heatKernel t z) w)
      = fun w : ℝ => -(w / (2 * t)) * heatKernel t w := by
    funext w; rw [deriv_heatKernel ht]
  rw [heq]; unfold heatKernel; fun_prop
/-- **Step 6.5b-2b: continuity of the full-kernel `x`-derivative in `y` on `[0,1]`.**
`y ↦ ∂ₓ K_full(t,x,y)` is continuous on `[0,1]`: by `hasDerivAt_intervalNeumann
FullKernel_fst` it is the sum of two lattice series, each continuous on the unit
window by `continuousOn_tsum` with the uniform majorant `heatGradUnitBound`. -/
theorem continuousOn_deriv_intervalNeumannFullKernel_fst {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousOn (fun y : ℝ => deriv (fun x : ℝ => intervalNeumannFullKernel t x y) x)
      (Set.Icc 0 1) := by
  have hcd := continuous_deriv_heatKernel ht
  have hfun : (fun y : ℝ => deriv (fun x : ℝ => intervalNeumannFullKernel t x y) x)
      = fun y : ℝ => (∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ)))
          + (∑' k : ℤ, deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))) := by
    funext y; exact (hasDerivAt_intervalNeumannFullKernel_fst ht x y).deriv
  rw [hfun]
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_tsum (fun k => (hcd.comp (by fun_prop)).continuousOn)
      (summable_heatGradUnitBound ht x) (fun k y hy => ?_)
    rw [Real.norm_eq_abs]
    refine abs_deriv_heatKernel_le_unitShift ht x k ?_
    rw [show x - y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = -y by ring, abs_neg]
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · refine continuousOn_tsum (fun k => (hcd.comp (by fun_prop)).continuousOn)
      (summable_heatGradUnitBound ht x) (fun k y hy => ?_)
    rw [Real.norm_eq_abs]
    refine abs_deriv_heatKernel_le_unitShift ht x k ?_
    rw [show x + y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = y by ring]
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
/-- The full-kernel `x`-derivative is interval-integrable in `y` on `[0,1]`. -/
theorem intervalIntegrable_deriv_intervalNeumannFullKernel_fst {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ => deriv (fun x : ℝ => intervalNeumannFullKernel t x y) x)
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact continuousOn_deriv_intervalNeumannFullKernel_fst ht x
/-- **Step 6.5b: the full-kernel gradient `L¹` bound.**  The `[0,1]` mass of the
full-Neumann-kernel `x`-derivative is the envelope-integrable constant:

  `∫₀¹ |∂ₓ K_full(t,x,y)| dy ≤ (1/√π)·t^(−1/2)`.

Monotone bound by the dominating lattice series (`abs_deriv_intervalNeumannFull
Kernel_fst_le`), Tonelli interchange `∫₀¹ ∑ₖ = ∑ₖ ∫₀¹`
(`integral_tsum_of_summable_integral_norm`, summable cell masses), and the tiling
value `tsum_cell_heatGrad_abs_integral_eq`. -/
theorem intervalNeumannFullKernel_deriv_abs_interval_integral_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y in (0 : ℝ)..1, |deriv (fun x : ℝ => intervalNeumannFullKernel t x y) x|)
      ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * t ^ (-(1 / 2) : ℝ) := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hcd := continuous_deriv_heatKernel ht
  have hAcont : ∀ k : ℤ,
      Continuous (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|) :=
    fun k => (hcd.comp (by fun_prop)).abs
  have hBcont : ∀ k : ℤ,
      Continuous (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|) :=
    fun k => (hcd.comp (by fun_prop)).abs
  have hAii : ∀ k : ℤ,
      IntervalIntegrable (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|)
        MeasureTheory.volume 0 1 := fun k => (hAcont k).intervalIntegrable 0 1
  have hBii : ∀ k : ℤ,
      IntervalIntegrable (fun y : ℝ => |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|)
        MeasureTheory.volume 0 1 := fun k => (hBcont k).intervalIntegrable 0 1
  set hk : ℤ → ℝ → ℝ := fun k y =>
    |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|
      + |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))| with hk_def
  have hk_nonneg : ∀ k y, 0 ≤ hk k y := fun k y => by rw [hk_def]; positivity
  have hu2 : Summable (fun k : ℤ => 2 * heatGradUnitBound t x k) :=
    (summable_heatGradUnitBound ht x).mul_left 2
  have hk_bound : ∀ (k : ℤ) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 → ‖hk k y‖ ≤ 2
    * heatGradUnitBound t x k := by
    intro k y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg k y)]
    have h1 := abs_deriv_heatKernel_le_unitShift ht x k (w := x - y + 2 * (k : ℝ))
      (by rw [show x - y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = -y by ring, abs_neg]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have h2 := abs_deriv_heatKernel_le_unitShift ht x k (w := x + y + 2 * (k : ℝ))
      (by rw [show x + y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = y by ring]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rw [hk_def]; linarith [h1, h2]
  have hDii : IntervalIntegrable (fun y : ℝ => ∑' k : ℤ, hk k y) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact continuousOn_tsum (fun k => ((hAcont k).add (hBcont k)).continuousOn) hu2 hk_bound
  -- Step 1: dominate by the lattice series.
  have hmono : (∫ y in (0 : ℝ)..1, |deriv (fun x : ℝ => intervalNeumannFullKernel t x y) x|)
      ≤ ∫ y in (0 : ℝ)..1, ∑' k : ℤ, hk k y := by
    refine intervalIntegral.integral_mono_on h01
      (intervalIntegrable_deriv_intervalNeumannFullKernel_fst ht x).abs hDii (fun y _ => ?_)
    rw [hk_def]
    exact abs_deriv_intervalNeumannFullKernel_fst_le ht x y
  refine hmono.trans (le_of_eq ?_)
  -- Step 2: Tonelli + the tiling value.
  have hμint : ∀ k : ℤ, Integrable (hk k) (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k
    rw [hk_def]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp ((hAii k).add (hBii k))
  have heq : ∀ k : ℤ,
      (∫ y, ‖hk k y‖ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
        = (∫ y in (0 : ℝ)..1, |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|)
            + (∫ y in (0 : ℝ)..1, |deriv (fun z : ℝ => heatKernel t z) (x + y + 2 * (k : ℝ))|) := by
    intro k
    have e1 : (∫ y, ‖hk k y‖ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
        = ∫ y in (0 : ℝ)..1, hk k y := by
      rw [intervalIntegral.integral_of_le h01]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun y => Real.norm_of_nonneg (hk_nonneg k y))
    rw [e1]
    exact intervalIntegral.integral_add (hAii k) (hBii k)
  have hμsum : Summable
      (fun k : ℤ => ∫ y, ‖hk k y‖ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (summable_cell_heatGrad_interval_integral ht x).congr (fun k => (heq k).symm)
  have key := integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) (F := hk) hμint hμsum
  calc (∫ y in (0 : ℝ)..1, ∑' k : ℤ, hk k y)
      = ∫ y, (∑' k : ℤ, hk k y) ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        intervalIntegral.integral_of_le h01
    _ = ∑' k : ℤ, ∫ y, hk k y ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := key.symm
    _ = ∑' k : ℤ,
          ((∫ y in (0 : ℝ)..1, |deriv (fun z : ℝ => heatKernel t z) (x - y + 2 * (k : ℝ))|)
            + (∫ y in (0 : ℝ)..1, |deriv (fun z : ℝ =>
              heatKernel t z) (x + y + 2 * (k : ℝ))|)) := by
        refine tsum_congr (fun k => ?_)
        rw [← intervalIntegral.integral_of_le h01]
        exact intervalIntegral.integral_add (hAii k) (hBii k)
    _ = Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * t ^ (-(1 / 2) : ℝ) := Chemotaxis.tsum_cell_heatGrad_abs_integral_eq ht x
/-- **Uniform constant bound on `∂ₓK_full` over `ball(x,1) × [0,1]`.**  For
`|z−x| ≤ 1` and `|y| ≤ 1` the kernel `x`-derivative is dominated by the fixed
constant `∑ₖ 2·heatGradWindowBound t x 2 k` (radius-2 window covers the whole
neighbourhood).  This is the constant dominating function for the differentiation
under the integral sign. -/
theorem abs_deriv_intervalNeumannFullKernel_fst_le_const {t : ℝ} (ht : 0 < t) (x : ℝ)
    {z y : ℝ} (hz : |z - x| ≤ 1) (hy : |y| ≤ 1) :
    |deriv (fun z : ℝ => intervalNeumannFullKernel t z y) z|
      ≤ ∑' k : ℤ, (heatGradWindowBound t x 2 k + heatGradWindowBound t x 2 k) := by
  refine (abs_deriv_intervalNeumannFullKernel_fst_le ht z y).trans ?_
  have hzb := abs_le.mp hz
  have hyb := abs_le.mp hy
  refine Summable.tsum_le_tsum (fun k => ?_)
    ((summable_abs_iff.mpr (latticeGaussianGradSummable ht (z - y))).add
      (summable_abs_iff.mpr (latticeGaussianGradSummable ht (z + y))))
    ((summable_heatGradWindowBound ht x 2).add (summable_heatGradWindowBound ht x 2))
  have h1 : |deriv (fun z : ℝ => heatKernel t z) (z - y + 2 * (k : ℝ))|
      ≤ heatGradWindowBound t x 2 k :=
    abs_deriv_heatKernel_le_windowShift ht x 2 k (by
      rw [show z - y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = z - x - y by ring]
      exact abs_le.mpr ⟨by linarith [hzb.1, hyb.2], by linarith [hzb.2, hyb.1]⟩)
  have h2 : |deriv (fun z : ℝ => heatKernel t z) (z + y + 2 * (k : ℝ))|
      ≤ heatGradWindowBound t x 2 k :=
    abs_deriv_heatKernel_le_windowShift ht x 2 k (by
      rw [show z + y + 2 * (k : ℝ) - (x + 2 * (k : ℝ)) = z - x + y by ring]
      exact abs_le.mpr ⟨by linarith [hzb.1, hyb.1], by linarith [hzb.2, hyb.2]⟩)
  linarith [h1, h2]
/-- **Differentiation under the integral for the full propagator.**  For `t > 0`
and bounded measurable `f` (`|f| ≤ Cf`), the full Neumann propagator
`z ↦ intervalFullSemigroupOperator t f z` is differentiable at `x`, with
derivative the integral of the kernel derivative:

  `HasDerivAt (S_full t f) (∫ y, ∂ₓK_full(t,·,y)·f y ∂(intervalMeasure 1)) x`.

`hasDerivAt_integral_of_dominated_loc_of_deriv_le` on `s = ball x 1`: the
constant dominating function `(∑ₖ 2·heatGradWindowBound t x 2 k)·Cf`
(`abs_deriv_intervalNeumannFullKernel_fst_le_const`, integrable on the finite
`intervalMeasure 1`); measurability from `continuousOn_intervalNeumannFullKernel
_snd` / `continuousOn_deriv_…`; pointwise derivative from
`hasDerivAt_intervalNeumannFullKernel_fst.mul_const`. -/
theorem intervalFullSemigroupOperator_hasDerivAt_fst {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (intervalMeasure 1))
    {Cf : ℝ} (hf : ∀ y, |f y| ≤ Cf) (x : ℝ) :
    HasDerivAt (fun z : ℝ => intervalFullSemigroupOperator t f z)
      (∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x
        * f y ∂(intervalMeasure 1)) x := by
  have : IsFiniteMeasure (intervalMeasure 1) := ⟨intervalMeasure_univ_lt_top 1⟩
  have hbdd : ∀ᵐ y ∂(intervalMeasure 1), ‖f y‖ ≤ Cf :=
    Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf y
  set M : ℝ := ∑' k : ℤ, (heatGradWindowBound t x 2 k + heatGradWindowBound t x 2 k) with hM
  have hMnn : 0 ≤ M := by
    rw [hM]; exact tsum_nonneg fun k => by
      unfold heatGradWindowBound heatGradPointwiseBound; positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := x)
    (bound := fun _ => M * Cf)
    (F := fun z y => intervalNeumannFullKernel t z y * f y)
    (F' := fun z y => deriv (fun z' : ℝ => intervalNeumannFullKernel t z' y) z * f y)
    (Metric.ball_mem_nhds x one_pos)
    ?hFmeas ?hFint ?hF'meas ?hbound ?hbdint ?hdiff).2
  case hFmeas =>
    exact Filter.Eventually.of_forall fun z =>
      ((continuousOn_intervalNeumannFullKernel_snd ht z).aestronglyMeasurable
        measurableSet_Icc).mul hf_meas
  case hFint =>
    exact ((continuousOn_intervalNeumannFullKernel_snd ht x).integrableOn_Icc).mul_bdd hf_meas hbdd
  case hF'meas =>
    exact ((continuousOn_deriv_intervalNeumannFullKernel_fst ht x).aestronglyMeasurable
      measurableSet_Icc).mul hf_meas
  case hbound =>
    simp only [intervalMeasure, intervalSet]
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun y hy z hz => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hz1 : |z - x| ≤ 1 := by
      rw [← Real.dist_eq]; exact le_of_lt (Metric.mem_ball.mp hz)
    have hy1 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact mul_le_mul (abs_deriv_intervalNeumannFullKernel_fst_le_const ht x hz1 hy1)
      (hf y) (abs_nonneg _) hMnn
  case hbdint => exact integrable_const _
  case hdiff =>
    refine Filter.Eventually.of_forall fun y z _ => ?_
    change HasDerivAt (fun z' : ℝ => intervalNeumannFullKernel t z' y * f y)
      (deriv (fun z' : ℝ => intervalNeumannFullKernel t z' y) z * f y) z
    rw [(hasDerivAt_intervalNeumannFullKernel_fst ht z y).deriv]
    exact (hasDerivAt_intervalNeumannFullKernel_fst ht z y).mul_const (f y)
/-- **Step 6.6 (bounding half): full-kernel gradient `L∞→L∞`, given the
differentiation-under-the-integral representation.**  For `|f| ≤ Cf`, once the
operator derivative is realised as the integral of the kernel derivative
(`hrepr` — the standard parametric-integral differentiation, the one residual
frontier), the `L∞→L∞` gradient bound is the `L¹` tiling bound `(1/√π)t^(−1/2)`
scaled by `Cf`:

  `|deriv (z ↦ intervalFullSemigroupOperator t f z) x| ≤ (1/√π)·t^(−1/2)·Cf`.

`|∫ ∂ₓK·f| ≤ ∫ |∂ₓK|·|f| ≤ Cf·∫₀¹|∂ₓK_full|` (`Icc`↔`Ioc` null-set bridge) and
`intervalNeumannFullKernel_deriv_abs_interval_integral_le` (Step 6.5b). -/
theorem intervalFullSemigroupOperator_deriv_Linfty_of_hasDerivAt
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (intervalMeasure 1))
    {Cf : ℝ} (hf : ∀ y, |f y| ≤ Cf) (x : ℝ)
    (hrepr : HasDerivAt (fun z : ℝ => intervalFullSemigroupOperator t f z)
        (∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x
          * f y ∂(intervalMeasure 1)) x) :
    |deriv (fun z : ℝ => intervalFullSemigroupOperator t f z) x|
      ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * t ^ (-(1 / 2) : ℝ) * Cf := by
  have hCf : 0 ≤ Cf := le_trans (abs_nonneg (f 0)) (hf 0)
  have hKint : Integrable (fun y : ℝ => deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x)
      (intervalMeasure 1) := by
    simp only [intervalMeasure, intervalSet]
    exact (continuousOn_deriv_intervalNeumannFullKernel_fst ht x).integrableOn_Icc
  have hbdd : ∀ᵐ y ∂(intervalMeasure 1), ‖f y‖ ≤ Cf :=
    Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hf y
  have hprod_int : Integrable
      (fun y : ℝ => deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x * f y)
      (intervalMeasure 1) := hKint.mul_bdd hf_meas hbdd
  -- the `L¹` bound on `|∂ₓK_full|` against the measure `intervalMeasure 1`.
  have hint_le : (∫ y, |deriv (fun z : ℝ =>
    intervalNeumannFullKernel t z y) x| ∂(intervalMeasure 1))
      ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant * t ^ (-(1
        / 2) : ℝ) := by
    have hcv : (∫ y, |deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x| ∂(intervalMeasure 1))
        = ∫ y in (0 : ℝ)..1, |deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x| := by
      simp only [intervalMeasure, intervalSet]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hcv]
    exact intervalNeumannFullKernel_deriv_abs_interval_integral_le ht x
  rw [hrepr.deriv]
  calc |∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x * f y ∂(intervalMeasure 1)|
      ≤ ∫ y, ‖deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x
        * f y‖ ∂(intervalMeasure 1) := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, |deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x|
      * Cf ∂(intervalMeasure 1) := by
        refine MeasureTheory.integral_mono hprod_int.norm (hKint.abs.mul_const Cf) (fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)
    _ = (∫ y, |deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x| ∂(intervalMeasure 1))
      * Cf := by
        rw [MeasureTheory.integral_mul_const]
    _ ≤ (HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant * t ^ (-(1 / 2) : ℝ))
      * Cf :=
        mul_le_mul_of_nonneg_right hint_le hCf
/-- **Step 6.6 — full-kernel gradient `L∞→L∞` estimate (UNCONDITIONAL).**  For
`t > 0` and bounded measurable `f` (`|f| ≤ Cf`), the full Neumann propagator has
the `t^(−1/2)`-integrable gradient bound

  `|deriv (z ↦ intervalFullSemigroupOperator t f z) x| ≤ (1/√π)·t^(−1/2)·Cf`.

Composition of the differentiation-under-the-integral representation
(`intervalFullSemigroupOperator_hasDerivAt_fst`) with the bounding half
(`…_of_hasDerivAt`, ultimately the `L¹` tiling bound Step 6.5b).  This is the
analogue of `intervalSemigroupOperator_deriv_Linfty_pointwise_sqrt_t` for the
FULL Neumann kernel — the estimate wiring the full operator into the Duhamel
`_clean` chain (Path-A (b)). -/
theorem intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (intervalMeasure 1))
    {Cf : ℝ} (hf : ∀ y, |f y| ≤ Cf) (x : ℝ) :
    |deriv (fun z : ℝ => intervalFullSemigroupOperator t f z) x|
      ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
          * t ^ (-(1 / 2) : ℝ) * Cf :=
  intervalFullSemigroupOperator_deriv_Linfty_of_hasDerivAt ht hf_meas hf x
    (intervalFullSemigroupOperator_hasDerivAt_fst ht hf_meas hf x)
end Chemotaxis.IntervalNeumannFullKernel
end


