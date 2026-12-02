-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:04.443401+00:00
-- url     : https://prove2.me/submissions/ee918c26-8bfc-4b9e-be9c-f2c13f94b8e3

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
import Theorems.hex_d2.hex_35.Thm_FiniteGraphFreeGroup_graphVertex_mem_graphVertexStar
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_55.hex_50.Thm_FiniteGraphFreeGroup_graphCover_source_lift
import Theorems.hex_ca.hex_31.Thm_FiniteGraphFreeGroup_graphCover_target_lift
import Theorems.hex_de.hex_73.Thm_FiniteGraphFreeGroup_graphRealizationMap_edgePath
import Theorems.hex_db.hex_1e.Thm_FiniteGraphFreeGroup_graphRealizationMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_edgePath
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_vertex


attribute [local simp] FiniteGraphFreeGroup.graphHalf_coe
attribute [local simp] FiniteGraphFreeGroup.graphHalf_pos
attribute [local simp] FiniteGraphFreeGroup.graphHalf_lt_one
attribute [local simp] FiniteGraphFreeGroup.graphHalf_not_lt_zero
attribute [local simp] FiniteGraphFreeGroup.one_not_lt_graphHalf
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_quotient
attribute [local simp] FiniteGraphFreeGroup.graphCoverRootVertex_projection
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_edge

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root v : V} (x : graphCoverVertexOver root v) :
    Set.SurjOn (graphCoverRealizationProjection root)
      (graphVertexStar x.1) (graphVertexStar v) := by
  intro y hy
  rcases hy with ⟨z, hz, hzy⟩
  cases z with
  | inl zv =>
      have hzv : graphVertexUnderlying zv = v := by
        simpa [graphVertexStarPre] using hz
      have hp :
          graphCoverRealizationProjection root (graphVertex (x.1)) =
            graphRealizationQuotient
              (Sum.inl (graphDiscreteVertex (graphVertexUnderlying zv))) := by
        change graphRealizationMap (graphCoverProjection root)
          (graphVertex (x.1)) = _
        rw [graphRealizationMap_vertex]
        exact congrArg graphVertex (x.2.trans hzv.symm)
      refine ⟨graphVertex (x.1), graphVertex_mem_graphVertexStar x.1, ?_⟩
      exact hp.trans hzy
  | inr z =>
      rcases z with ⟨ze, t⟩
      let e : Quiver.Total V := graphEdgeUnderlying ze
      have hze : ze = graphDiscreteEdge e := by
        simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
          (WithTopology.toTopology_ofTopology ze).symm
      rw [hze] at hzy
      change ((e.left = v ∧ t < graphHalf) ∨
        (e.right = v ∧ graphHalf < t)) at hz
      rcases hz with hz | hz
      · obtain ⟨d, hdl, hde⟩ := graphCover_source_lift x.1 e
          (x.2.trans hz.1.symm)
        refine ⟨graphEdgePath d t, ?_, ?_⟩
        · refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, rfl⟩
          simp [graphVertexStarPre, graphEdgeUnderlying, graphDiscreteEdge,
            hdl, hz.2]
        · calc
            graphCoverRealizationProjection root (graphEdgePath d t) =
                graphEdgePath
                  (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
              exact graphRealizationMap_edgePath
                (graphCoverProjection root) d t
            _ = graphEdgePath e t := by rw [hde]
            _ = y := hzy
      · obtain ⟨d, hdr, hde⟩ := graphCover_target_lift x.1 e
          (hz.1.trans x.2.symm)
        refine ⟨graphEdgePath d t, ?_, ?_⟩
        · refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, rfl⟩
          simp [graphVertexStarPre, graphEdgeUnderlying, graphDiscreteEdge,
            hdr, hz.2]
        · calc
            graphCoverRealizationProjection root (graphEdgePath d t) =
                graphEdgePath
                  (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
              exact graphRealizationMap_edgePath
                (graphCoverProjection root) d t
            _ = graphEdgePath e t := by rw [hde]
            _ = y := hzy
end FiniteGraphFreeGroup
