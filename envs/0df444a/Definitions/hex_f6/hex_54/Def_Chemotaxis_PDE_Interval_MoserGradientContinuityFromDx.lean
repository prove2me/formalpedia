-- Prove2me | Definitions.hex_f6.hex_54.Def_Chemotaxis_PDE_Interval_MoserGradientContinuityFromDx
-- name    : Chemotaxis_PDE_Interval_MoserGradientContinuityFromDx
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:27.023281+00:00
-- url     : https://prove2.me/theorems/f654d754-17ca-54a2-831a-540f0a059697
-- title:
--   Continuity of integration over a fixed spatial interval
-- statement:
--   This auxiliary fact states that if $F$ is jointly continuous on $[a,b]\times[0,1]$, then the parameter-dependent integral
--   $$
--   t\longmapsto\int_0^1 F(t,y)\,dy
--   $$
--   is continuous on $[a,b]$.
--
--   The result transfers joint continuity of an integrand on the rectangle to time continuity of its spatial integral, as needed for integrated gradient quantities.
-- source:
--   Chemotaxis/PDE/Interval/MoserGradientContinuityFromDx.lean, lines 33-103, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.MoserGradientIntegrability
/-- If an integrand is jointly continuous on `[a,b] × [0,1]`, then its integral
over `[0,1]` is continuous in the parameter on `[a,b]`. -/
lemma continuousOn_intervalIntegral_zero_one_of_continuousOn_Icc_prod
    {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hFcont :
      ContinuousOn (Function.uncurry F)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s => ∫ y in (0 : ℝ)..1, F s y) (Set.Icc a b) := by
  let I : Set ℝ := Set.Icc a b
  let K : Set (ℝ × ℝ) := I ×ˢ Set.Icc (0 : ℝ) 1
  have hKcompact : IsCompact K := by
    dsimp [K, I]
    exact isCompact_Icc.prod isCompact_Icc
  have hFcontI : ContinuousOn (Function.uncurry F) K := by
    simpa [K, I] using hFcont
  obtain ⟨B, hB⟩ := hKcompact.bddAbove_image hFcontI.norm
  set B' : ℝ := max B 0 with hB'def
  have hFbd : ∀ s ∈ I, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖F s y‖ ≤ B' := by
    intro s hs y hy
    have hBy : ‖Function.uncurry F (s, y)‖ ≤ B :=
      hB (Set.mem_image_of_mem _ (Set.mem_prod.mpr ⟨hs, hy⟩))
    exact le_trans hBy (le_max_left _ _)
  have hslice_cont : ∀ s ∈ I, ContinuousOn (F s) (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hmaps : Set.MapsTo (fun y : ℝ => ((s, y) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) K := by
      intro y hy
      exact Set.mem_prod.mpr ⟨hs, hy⟩
    have hpair_cont : ContinuousOn (fun y : ℝ => ((s, y) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hcomp :
        ContinuousOn
          ((Function.uncurry F) ∘ fun y : ℝ => ((s, y) : ℝ × ℝ))
          (Set.Icc (0 : ℝ) 1) :=
      hFcontI.comp hpair_cont hmaps
    simpa [Function.comp_def, Function.uncurry] using hcomp
  have hcontI :
      ContinuousOn (fun s => ∫ y in (0 : ℝ)..1, F s y) I := by
    intro s₀ hs₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _y : ℝ => B') ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_cont_uIcc : ContinuousOn (F s) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hslice_cont s hs
      exact
        (hs_cont_uIcc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      exact hFbd s hs y ⟨hy.1.le, hy.2⟩
    · refine Filter.Eventually.of_forall (fun y hy => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      have hparam_cont : ContinuousWithinAt (fun s => F s y) I s₀ := by
        have hmaps : Set.MapsTo (fun s : ℝ => ((s, y) : ℝ × ℝ))
            I K := by
          intro s hs
          exact Set.mem_prod.mpr ⟨hs, hyIcc⟩
        have hpair_cont : ContinuousOn (fun s : ℝ => ((s, y) : ℝ × ℝ)) I :=
          continuousOn_id.prodMk continuousOn_const
        have hcomp :
            ContinuousOn
              ((Function.uncurry F) ∘ fun s : ℝ => ((s, y) : ℝ × ℝ)) I :=
          hFcontI.comp hpair_cont hmaps
        simpa [Function.comp_def, Function.uncurry] using
          hcomp.continuousWithinAt hs₀
      exact hparam_cont
  simpa [I] using hcontI
end Chemotaxis.IntervalDomainExistence.MoserGradientIntegrability
end
end


