-- Prove2me | solution 1 for HsVirial.connectedEdgeSubsets_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:28.818734+00:00
-- url     : https://prove2.me/submissions/cf406093-e75c-4668-950f-a86642a8f452

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_6c.hex_72.Thm_HsVirial_activeEdgeFinset_subset_complete
import Theorems.hex_82.hex_d9.Thm_HsVirial_graphEdgeFinset_overlapGraph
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
omit [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution (x : Sym2 V → Bool) :
    connectedEdgeSubsets (overlapGraph x) =
      (completeConnectedEdgeSubsets).filter (fun A => A ⊆ activeEdgeFinset x) := by
  ext A
  simp only [connectedEdgeSubsets, completeConnectedEdgeSubsets,
    Finset.mem_filter, Finset.mem_powerset]
  rw [graphEdgeFinset_overlapGraph]
  constructor
  · rintro ⟨hactive, hconn⟩
    exact ⟨⟨hactive.trans (activeEdgeFinset_subset_complete x), hconn⟩, hactive⟩
  · rintro ⟨⟨_, hconn⟩, hactive⟩
    exact ⟨hactive, hconn⟩
end HsVirial
