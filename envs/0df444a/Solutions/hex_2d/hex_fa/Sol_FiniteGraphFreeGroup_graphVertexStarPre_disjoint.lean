-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphVertexStarPre_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:30.070616+00:00
-- url     : https://prove2.me/submissions/b62df4e1-b32c-4239-9c59-cd6306370a97

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_93.hex_0c.Thm_FiniteGraphFreeGroup_graphHalf_coe
import Theorems.hex_7e.hex_b6.Thm_FiniteGraphFreeGroup_graphHalf_pos
import Theorems.hex_e7.hex_fb.Thm_FiniteGraphFreeGroup_graphHalf_lt_one
import Theorems.hex_d1.hex_e4.Thm_FiniteGraphFreeGroup_graphHalf_not_lt_zero
import Theorems.hex_99.hex_50.Thm_FiniteGraphFreeGroup_one_not_lt_graphHalf
import Theorems.hex_de.hex_73.Thm_FiniteGraphFreeGroup_graphRealizationMap_edgePath
import Theorems.hex_db.hex_1e.Thm_FiniteGraphFreeGroup_graphRealizationMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_edgePath
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_vertex


attribute [local simp] FiniteGraphFreeGroup.graphHalf_coe
attribute [local simp] FiniteGraphFreeGroup.graphHalf_pos
attribute [local simp] FiniteGraphFreeGroup.graphHalf_lt_one
attribute [local simp] FiniteGraphFreeGroup.graphHalf_not_lt_zero
attribute [local simp] FiniteGraphFreeGroup.one_not_lt_graphHalf

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    {v w : V} (hvw : v ≠ w) :
    Disjoint (graphVertexStarPre v) (graphVertexStarPre w) := by
  rw [Set.disjoint_left]
  intro z hzv hzw
  cases z with
  | inl z =>
      exact hvw (by
        have hv : graphVertexUnderlying z = v := by simpa [graphVertexStarPre] using hzv
        have hw : graphVertexUnderlying z = w := by simpa [graphVertexStarPre] using hzw
        exact hv.symm.trans hw)
  | inr z =>
      rcases z with ⟨z, t⟩
      change (((graphEdgeUnderlying z).left = v ∧ t < graphHalf) ∨
        ((graphEdgeUnderlying z).right = v ∧ graphHalf < t)) at hzv
      change (((graphEdgeUnderlying z).left = w ∧ t < graphHalf) ∨
        ((graphEdgeUnderlying z).right = w ∧ graphHalf < t)) at hzw
      rcases hzv with hzv | hzv <;> rcases hzw with hzw | hzw
      · exact hvw (hzv.1.symm.trans hzw.1)
      · exact (not_lt_of_ge (le_of_lt hzw.2)) hzv.2
      · exact (not_lt_of_ge (le_of_lt hzv.2)) hzw.2
      · exact hvw (hzv.1.symm.trans hzw.1)
end FiniteGraphFreeGroup
