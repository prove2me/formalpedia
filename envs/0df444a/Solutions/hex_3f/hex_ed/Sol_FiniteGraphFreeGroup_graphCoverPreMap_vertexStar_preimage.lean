-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverPreMap_vertexStar_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:50.413571+00:00
-- url     : https://prove2.me/submissions/c7671bea-95cb-4c79-bd06-ea7b2fca2b51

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
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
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

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    {root v : V} :
    graphRealizationPreMap (graphCoverProjection root) ⁻¹'
        graphVertexStarPre v =
      ⋃ x : graphCoverVertexOver root v, graphVertexStarPre x.1 := by
  ext z
  cases z with
  | inl z =>
      constructor
      · intro hz
        have hz' : (graphVertexUnderlying z).1 = v := by
          simpa [graphRealizationPreMap, graphVertexStarPre,
            graphCoverProjection, graphVertexUnderlying,
            graphDiscreteVertex] using hz
        refine Set.mem_iUnion.mpr ?_
        refine ⟨⟨graphVertexUnderlying z, hz'⟩, ?_⟩
        simp [graphVertexStarPre]
      · intro hz
        rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
        have hx' : graphVertexUnderlying z = x.1 := by
          simpa [graphVertexStarPre] using hx
        simpa [graphRealizationPreMap, graphVertexStarPre,
          graphCoverProjection, graphVertexUnderlying,
          graphDiscreteVertex, hx', x.2]
  | inr z =>
      rcases z with ⟨z, t⟩
      let e : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying z
      constructor
      · intro hz
        change ((e.left.1 = v ∧ t < graphHalf) ∨
          (e.right.1 = v ∧ graphHalf < t)) at hz
        rcases hz with hz | hz
        · have he : e.left.1 = v := hz.1
          refine Set.mem_iUnion.mpr ⟨⟨e.left, hz.1⟩, ?_⟩
          simp only [graphVertexStarPre]
          exact Or.inl ⟨rfl, hz.2⟩
        · have he : e.right.1 = v := hz.1
          refine Set.mem_iUnion.mpr ⟨⟨e.right, hz.1⟩, ?_⟩
          simp only [graphVertexStarPre]
          exact Or.inr ⟨rfl, hz.2⟩
      · intro hz
        rcases Set.mem_iUnion.mp hz with ⟨x, hx⟩
        change ((e.left.1 = v ∧ t < graphHalf) ∨
          (e.right.1 = v ∧ graphHalf < t))
        change (e.left = x.1 ∧ t < graphHalf) ∨
          (e.right = x.1 ∧ graphHalf < t) at hx
        rcases hx with hx | hx
        · exact Or.inl ⟨(by
            calc
              e.left.1 = x.1.1 := congrArg Sigma.fst hx.1
              _ = v := x.2), hx.2⟩
        · exact Or.inr ⟨(by
            calc
              e.right.1 = x.1.1 := congrArg Sigma.fst hx.1
              _ = v := x.2), hx.2⟩
end FiniteGraphFreeGroup
