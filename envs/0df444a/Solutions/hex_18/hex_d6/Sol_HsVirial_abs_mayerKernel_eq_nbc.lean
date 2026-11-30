-- Prove2me | solution 1 for HsVirial.abs_mayerKernel_eq_nbc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:42.96603+00:00
-- url     : https://prove2.me/submissions/a90113a4-71a3-4958-a731-da171e98b2d8

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_34.hex_f4.Thm_HsVirial_mayerKernel_eq_m
import Theorems.hex_3f.hex_e0.Thm_HsVirial_m_eq_signed_NBC_of_connected
import Theorems.hex_25.hex_30.Thm_HsVirial_intMagnitude_signed_nat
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
open Classical
namespace HsVirial
theorem _root_.solution (x : Sym2 V → Bool) :
    intMagnitude (mayerKernel x) =
      if (overlapGraph x).Connected then (NBC (overlapGraph x) : ℝ≥0∞) else 0 := by
  classical
  rw [mayerKernel_eq_m]
  by_cases hG : (overlapGraph x).Connected
  · rw [if_pos hG, m_eq_signed_NBC_of_connected hG]
    exact intMagnitude_signed_nat _ _
  · rw [if_neg hG]
    have hzero : connectedEdgeSubsets (overlapGraph x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      have hA' := Finset.mem_filter.mp hA
      have hle : SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤ overlapGraph x := by
        apply (SimpleGraph.fromEdgeSet_le (overlapGraph x)).mpr
        intro e he
        exact mem_graphEdgeFinset.mp
          ((Finset.mem_powerset.mp hA'.1) (by simpa using he.1))
      exact hG (SimpleGraph.Connected.mono hle hA'.2)
    simp [m, hzero, intMagnitude]
end HsVirial
