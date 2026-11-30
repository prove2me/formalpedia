-- Prove2me | solution 1 for HsVirial.mayerKernel_eq_m
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:55.453024+00:00
-- url     : https://prove2.me/submissions/a975894e-1cbf-4063-93ab-f6ea4dce4a4c

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_82.hex_d9.Thm_HsVirial_graphEdgeFinset_overlapGraph
import Theorems.hex_d5.hex_67.Thm_HsVirial_bond_prod_of_subset_active
import Theorems.hex_b4.hex_69.Thm_HsVirial_bond_prod_eq_zero_of_not_subset_active
import Theorems.hex_39.hex_1c.Thm_HsVirial_connectedEdgeSubsets_overlap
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
    mayerKernel x = m (overlapGraph x) := by
  classical
  have hrestrict :
      (∑ A ∈ completeConnectedEdgeSubsets, ∏ e ∈ A, bond x e) =
        ∑ A ∈ (completeConnectedEdgeSubsets).filter
          (fun A => A ⊆ activeEdgeFinset x), ∏ e ∈ A, bond x e := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A hA
    by_cases h : A ⊆ activeEdgeFinset x
    · simp [h]
    · have hzero : (∏ e ∈ A, bond x e) = 0 := by
        exact bond_prod_eq_zero_of_not_subset_active h
      simp [h, hzero]
  calc
    mayerKernel x =
        ∑ A ∈ (completeConnectedEdgeSubsets).filter
          (fun A => A ⊆ activeEdgeFinset x), ∏ e ∈ A, bond x e := by
      exact hrestrict
    _ = ∑ A ∈ connectedEdgeSubsets (overlapGraph x),
          ∏ e ∈ A, bond x e := by
      rw [connectedEdgeSubsets_overlap]
    _ = m (overlapGraph x) := by
      rw [m]
      apply Finset.sum_congr rfl
      intro A hA
      have hAground : A ⊆ graphEdgeFinset (overlapGraph x) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      rw [graphEdgeFinset_overlapGraph] at hAground
      exact bond_prod_of_subset_active hAground
end HsVirial
