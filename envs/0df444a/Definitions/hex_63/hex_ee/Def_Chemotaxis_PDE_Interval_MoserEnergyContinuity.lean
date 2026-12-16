-- Prove2me | Definitions.hex_63.hex_ee.Def_Chemotaxis_PDE_Interval_MoserEnergyContinuity
-- name    : Chemotaxis_PDE_Interval_MoserEnergyContinuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:05.471407+00:00
-- url     : https://prove2.me/theorems/63eeda10-8403-5d25-aca4-e8327395b3e0
-- title:
--   Prescribed initial slices and uniform control on the interval
-- statement:
--   For a trajectory $u$ on $[0,1]$ and a prescribed datum $u_0$, the modified trajectory $\widehat u$ is defined by
--   $$
--   \widehat u(t,x)=\begin{cases}u_0(x)&t=0,\\u(t,x)&t\ne0.\end{cases}
--   $$
--   A continuous function on $[0,1]$ has a zero extension whose restriction to $[0,1]$ is continuous. No continuity of the extension on all of $\mathbb R$ is asserted. The auxiliary norm facts state that if $|f|$ is bounded above on $[0,1]$, then $|f(x)|\le\|f\|_\infty$ for every $x\in[0,1]$. If also $\|f\|_\infty<\varepsilon$, then $|f(x)|<\varepsilon$ for every $x\in[0,1]$. For real-valued functions on a common set, boundedness of $|f|$ and $|g|$ implies boundedness of $|f-g|$.
--
--   The modification fixes the time-zero value without changing the trajectory at positive times. The auxiliary facts permit uniform estimates for differences of bounded slices to be used as pointwise estimates on the closed interval.
-- source:
--   Chemotaxis/PDE/Interval/MoserEnergyContinuity.lean, lines 32-124, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open scoped Interval
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.MoserEnergyContinuity
local instance : TopologicalSpace intervalDomain.Point :=
  inferInstanceAs (TopologicalSpace intervalDomainPoint)
/-- Replace only the stored zero-time slice of a trajectory by the prescribed
initial datum.  Positive-time PDE/classical statements are unaffected. -/
def intervalDomainWithInitialSlice
    (u₀ : intervalDomain.Point → ℝ)
    (u : ℝ → intervalDomain.Point → ℝ) :
    ℝ → intervalDomain.Point → ℝ :=
  fun t x => if t = 0 then u₀ x else u t x
/-- Continuity of the concrete interval-domain lift on `[0,1]` from subtype
continuity.  The full zero extension need not be continuous on all of `ℝ`. -/
theorem intervalDomain_lift_continuousOn_Icc_of_continuous
    {f : intervalDomain.Point → ℝ} (hf : Continuous f) :
    ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext ⟨y, hy⟩
    simp only [Set.domRestrict_apply, intervalDomainLift]
    rw [dif_pos hy]
  rw [heq]
  exact hf
/-- For a bounded slice, the concrete interval-domain sup norm dominates every
pointwise absolute value. -/
theorem intervalDomain_abs_le_supNorm_of_bddAbove
    {f : intervalDomain.Point → ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x|))) :
    ∀ x : intervalDomain.Point, |f x| ≤ intervalDomain.supNorm f := by
  intro x
  change |f x| ≤ intervalDomainSupNorm f
  unfold intervalDomainSupNorm
  exact le_csSup hbdd ⟨x, rfl⟩
/-- If the concrete sup norm is strictly below `ε`, then every pointwise
absolute value is strictly below `ε`. -/
theorem intervalDomain_pointwise_abs_lt_of_supNorm_lt
    {f : intervalDomain.Point → ℝ} {ε : ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x|)))
    (hsup : intervalDomain.supNorm f < ε) :
    ∀ x : intervalDomain.Point, |f x| < ε := by
  intro x
  exact lt_of_le_of_lt
    (intervalDomain_abs_le_supNorm_of_bddAbove hbdd x) hsup
/-- If two slices are bounded in absolute value, so is their difference. -/
theorem bddAbove_abs_sub_of_bddAbove_abs
    {X : Type*} {f g : X → ℝ}
    (hf : BddAbove (Set.range (fun x : X => |f x|)))
    (hg : BddAbove (Set.range (fun x : X => |g x|))) :
    BddAbove (Set.range (fun x : X => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hf_le : |f x| ≤ Mf := hMf ⟨x, rfl⟩
  have hg_le : |g x| ≤ Mg := hMg ⟨x, rfl⟩
  calc
    |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
    _ ≤ Mf + Mg := add_le_add hf_le hg_le
end Chemotaxis.IntervalDomainExistence.MoserEnergyContinuity
end
end


