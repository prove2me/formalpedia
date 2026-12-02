-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:09:12.172661+00:00
-- url     : https://prove2.me/submissions/39531387-46eb-4855-88c9-718b8a264c5f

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
import Theorems.hex_c5.hex_24.Thm_FiniteGraphFreeGroup_graphRealization_interior_eqvGen_eq
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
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
    {V : Type u} [Quiver.{u} V] {root : V}
    (d : Quiver.Total (graphCoverVertex root)) :
    Set.InjOn (graphCoverRealizationProjection root)
      (graphEdgeInterior d) := by
  intro a ha b hb hab
  rcases ha with ⟨a₀, ha₀, rfl⟩
  rcases hb with ⟨b₀, hb₀, rfl⟩
  cases a₀ with
  | inl av =>
      simp [graphEdgeInteriorPre] at ha₀
  | inr az =>
      rcases az with ⟨az, t⟩
      change az = graphDiscreteEdge d ∧ t ∈ Ioo (0 : I) 1 at ha₀
      rcases ha₀ with ⟨rfl, hta⟩
      cases b₀ with
      | inl bv =>
          simp [graphEdgeInteriorPre] at hb₀
      | inr bz =>
          rcases bz with ⟨bz, t'⟩
          change bz = graphDiscreteEdge d ∧ t' ∈ Ioo (0 : I) 1 at hb₀
          rcases hb₀ with ⟨rfl, htb⟩
          have hbase :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge (graphCoverEdgeProjection root d), t⟩) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge (graphCoverEdgeProjection root d), t'⟩) := by
            change graphCoverRealizationProjection root
                (graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, t⟩)) =
              graphCoverRealizationProjection root
                (graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, t'⟩)) at hab
            simpa [graphRealizationMap_quotient,
              graphCoverRealizationProjection, graphCoverPreMap_edge,
              graphCoverEdgeProjection] using hab
          have hteq := graphRealization_interior_eqvGen_eq
            hta.1 hta.2 htb.1 htb.2 (Quotient.exact hbase)
          simpa [hteq.2]
end FiniteGraphFreeGroup
