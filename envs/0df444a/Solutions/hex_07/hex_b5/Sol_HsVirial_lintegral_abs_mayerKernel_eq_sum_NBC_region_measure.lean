-- Prove2me | solution 1 for HsVirial.lintegral_abs_mayerKernel_eq_sum_NBC_region_measure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:55.102637+00:00
-- url     : https://prove2.me/submissions/15d40f8e-822a-4368-a2e6-37ca056f13b0

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_a4.hex_3c.Thm_HsVirial_nbc_tree_decomposition_region
import Theorems.hex_18.hex_d6.Thm_HsVirial_abs_mayerKernel_eq_nbc
import Theorems.hex_6e.hex_9a.Thm_HsVirial_measurable_nbcRegion_indicator
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (active : X → Sym2 V → Bool)
    (hmeas : ∀ T ∈ treeUniverse, MeasurableSet (nbcRegion active T)) :
    (∫⁻ x, absMayerIntegrand active x ∂μ) =
      ∑ T ∈ treeUniverse, μ (nbcRegion active T) := by
  classical
  have hpoint : ∀ x : X,
      absMayerIntegrand active x =
        ∑ T ∈ treeUniverse,
          (nbcRegion active T).indicator (fun _ : X => (1 : ℝ≥0∞)) x := by
    intro x
    calc
      absMayerIntegrand active x = intMagnitude (mayerKernel (active x)) := rfl
      _ = if (overlapGraph (active x)).Connected then
          (NBC (overlapGraph (active x)) : ℝ≥0∞) else 0 :=
        abs_mayerKernel_eq_nbc (active x)
      _ = ((if (overlapGraph (active x)).Connected then
          NBC (overlapGraph (active x)) else 0 : Nat) : ℝ≥0∞) := by simp
      _ = ((∑ T ∈ treeUniverse,
          if x ∈ nbcRegion active T then 1 else 0 : Nat) : ℝ≥0∞) := by
        exact congrArg (fun n : Nat => (n : ℝ≥0∞))
          (nbc_tree_decomposition_region active x)
      _ = ∑ T ∈ treeUniverse,
          (nbcRegion active T).indicator (fun _ : X => (1 : ℝ≥0∞)) x := by
        simp [Set.indicator]
  rw [show (fun x => absMayerIntegrand active x) =
      (fun x => ∑ T ∈ treeUniverse,
        (nbcRegion active T).indicator (fun _ : X => (1 : ℝ≥0∞)) x) by
    funext x
    exact hpoint x]
  rw [MeasureTheory.lintegral_finsetSum treeUniverse]
  · apply Finset.sum_congr rfl
    intro T hT
    simpa using
      (MeasureTheory.lintegral_indicator_const (μ := μ)
        (s := nbcRegion active T) (hmeas T hT) 1)
  · intro T hT
    exact measurable_nbcRegion_indicator active hT (hmeas T hT)
end HsVirial
