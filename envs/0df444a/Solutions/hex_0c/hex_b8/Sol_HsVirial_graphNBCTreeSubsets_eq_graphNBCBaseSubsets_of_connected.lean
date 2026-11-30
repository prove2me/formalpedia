-- Prove2me | solution 1 for HsVirial.graphNBCTreeSubsets_eq_graphNBCBaseSubsets_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:29.499143+00:00
-- url     : https://prove2.me/submissions/8919aa68-c01e-43dd-862c-42f2fe1093f3

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_24.hex_d9.Thm_HsVirial_graphSpanning_iff_connected_of_connected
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
    {G : SimpleGraph V} (hG : G.Connected) :
    graphNBCTreeSubsets G = graphNBCBaseSubsets G := by
  classical
  ext A
  simp only [graphNBCTreeSubsets, graphNBCBaseSubsets, Finset.mem_filter,
    Finset.mem_powerset]
  constructor
  · rintro ⟨hA, hforest, hconn, hgood⟩
    have hspan :=
      (graphSpanning_iff_connected_of_connected hG hA).mpr hconn
    exact ⟨hA, hforest, hspan, hgood⟩
  · rintro ⟨hA, hforest, hspan, hgood⟩
    have hconn :=
      (graphSpanning_iff_connected_of_connected hG hA).mp hspan
    exact ⟨hA, hforest, hconn, hgood⟩
end HsVirial
