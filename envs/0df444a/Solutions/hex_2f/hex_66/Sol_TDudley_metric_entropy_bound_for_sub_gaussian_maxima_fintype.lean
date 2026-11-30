-- Prove2me | solution 1 for TDudley.metric_entropy_bound_for_sub_gaussian_maxima_fintype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:02.669828+00:00
-- url     : https://prove2.me/submissions/599e9bc9-3581-4bec-a35f-3936c09e142e

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_74.hex_05.Thm_TDudley_metric_entropy_bound_for_sub_gaussian_maxima
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [MeasurableSpace α]
  {ι : Type*} [Fintype ι] [Nonempty ι]
  {Y : ι → α → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : Measure α} [IsProbabilityMeasure μ]
  (h_sg : ∀ i, IsSubGaussian (Y i) σ_sq μ) :
  ∫ x, (⨆ i, Y i x) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (Fintype.card ι)) := by
    convert ( metric_entropy_bound_for_sub_gaussian_maxima _ _ _ );
    any_goals assumption;
    rotate_left;
    exact Fintype.card_pos;
    exact fun k => Y ( Fintype.equivFin ι |> Equiv.symm <| k );
    · exact fun k => h_sg _;
    · rw [ ← Equiv.iSup_comp ( Fintype.equivFin ι |> Equiv.symm ) ]
end TDudley
