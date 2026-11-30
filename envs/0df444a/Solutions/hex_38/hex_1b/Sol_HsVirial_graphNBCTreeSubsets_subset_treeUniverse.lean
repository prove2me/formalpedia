-- Prove2me | solution 1 for HsVirial.graphNBCTreeSubsets_subset_treeUniverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:26:35.544718+00:00
-- url     : https://prove2.me/submissions/9f1b5266-35f9-4cf5-b908-86780b4308ab

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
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
    {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : A ∈ graphNBCTreeSubsets G) :
    A ∈ treeUniverse := by
  classical
  rcases Finset.mem_filter.mp hA with ⟨hAground, hforest, hconn, _⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · apply Finset.mem_powerset.mpr
    intro e he
    apply mem_graphEdgeFinset.mpr
    exact SimpleGraph.edgeSet_mono (by simp)
      (mem_graphEdgeFinset.mp ((Finset.mem_powerset.mp hAground) he))
  · exact ⟨hconn, hforest.2⟩
end HsVirial
