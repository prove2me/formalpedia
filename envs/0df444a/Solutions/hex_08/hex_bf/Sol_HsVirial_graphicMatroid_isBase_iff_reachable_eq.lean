-- Prove2me | solution 1 for HsVirial.graphicMatroid_isBase_iff_reachable_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:23.248126+00:00
-- url     : https://prove2.me/submissions/ddf15949-65bc-4c13-97e9-aac0a3b9c605

import Definitions.hex_31.hex_4c.Def_NBCGraph
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Theorems.hex_bb.hex_78.Thm_HsVirial_edgeSet_fromEdgeSet_of_subset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_77.hex_0b.Thm_HsVirial_graphicMatroid_indep_finset
import Theorems.hex_73.hex_70.Thm_HsVirial_fromEdgeSet_le_of_graphForest
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


attribute [local simp] HsVirial.graphicMatroid_ground

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {B : Finset (Sym2 V)}
    (hB : IsGraphForest G B) :
    (graphicMatroid G).IsBase (B : Set (Sym2 V)) ↔
      (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Reachable = G.Reachable := by
  classical
  constructor
  · intro hBbase
    apply (SimpleGraph.maximal_isAcyclic_iff_reachable_eq
      (fromEdgeSet_le_of_graphForest hB) hB.2).mp
    rw [maximal_iff]
    refine ⟨⟨fromEdgeSet_le_of_graphForest hB, hB.2⟩, ?_⟩
    intro H hH hBH
    have hHedge : graphEdgeFinset H ⊆ graphEdgeFinset G := by
      intro e he
      apply mem_graphEdgeFinset.mpr
      exact SimpleGraph.edgeSet_mono hH.1 (mem_graphEdgeFinset.mp he)
    have hHforest : IsGraphForest G (graphEdgeFinset H) := by
      refine ⟨?_, ?_⟩
      · intro e he
        exact SimpleGraph.edgeSet_mono hH.1 (mem_graphEdgeFinset.mp he)
      · rw [show SimpleGraph.fromEdgeSet (graphEdgeFinset H : Set (Sym2 V)) = H by
          rw [coe_graphEdgeFinset]
          exact SimpleGraph.fromEdgeSet_edgeSet H]
        exact hH.2
    have hBsubH : B ⊆ graphEdgeFinset H :=
      finset_subset_graphEdgeFinset_of_fromEdgeSet_le hB hBH
    have hHind : (graphicMatroid G).Indep
        (graphEdgeFinset H : Set (Sym2 V)) :=
      (graphicMatroid_indep_finset).mpr hHforest
    have hmax := (maximal_subset_iff.mp
      (Matroid.isBase_iff_maximal_indep.mp hBbase)).2
    have hsetEq : (B : Set (Sym2 V)) =
        (graphEdgeFinset H : Set (Sym2 V)) :=
      hmax hHind (Finset.coe_subset.mpr hBsubH)
    apply SimpleGraph.edgeSet_inj.mp
    rw [edgeSet_fromEdgeSet_of_subset hB.1, ← coe_graphEdgeFinset H]
    exact hsetEq
  · intro hreach
    rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
    refine ⟨(graphicMatroid_indep_finset).mpr hB, ?_⟩
    intro I hI hBI
    let IF : Finset (Sym2 V) := (Set.toFinite I).toFinset
    have hIF : (IF : Set (Sym2 V)) = I := by
      exact (Set.toFinite I).coe_toFinset
    have hIForest : IsGraphForest G IF := by
      apply (graphicMatroid_indep_finset).mp
      rw [hIF]
      exact hI
    have hBsubIF : B ⊆ IF := by
      intro e he
      apply (Set.toFinite I).mem_toFinset.mpr
      exact hBI (by simpa using he)
    have hIFleG : SimpleGraph.fromEdgeSet (IF : Set (Sym2 V)) ≤ G :=
      fromEdgeSet_le_of_graphForest hIForest
    have hBgraph : SimpleGraph.fromEdgeSet (B : Set (Sym2 V)) ≤
        SimpleGraph.fromEdgeSet (IF : Set (Sym2 V)) := by
      apply SimpleGraph.fromEdgeSet_mono
      intro e he
      exact hBsubIF (by simpa using he)
    have hmax := (SimpleGraph.maximal_isAcyclic_iff_reachable_eq
      (fromEdgeSet_le_of_graphForest hB) hB.2).mpr hreach
    have hgraphEq : SimpleGraph.fromEdgeSet (B : Set (Sym2 V)) =
        SimpleGraph.fromEdgeSet (IF : Set (Sym2 V)) :=
      (maximal_iff.mp hmax).2 ⟨hIFleG, hIForest.2⟩ hBgraph
    have hsetEq : (B : Set (Sym2 V)) = (IF : Set (Sym2 V)) := by
      calc
        (B : Set (Sym2 V)) =
            (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).edgeSet :=
          (edgeSet_fromEdgeSet_of_subset hB.1).symm
        _ = (SimpleGraph.fromEdgeSet (IF : Set (Sym2 V))).edgeSet :=
          congrArg SimpleGraph.edgeSet hgraphEq
        _ = (IF : Set (Sym2 V)) :=
          edgeSet_fromEdgeSet_of_subset hIForest.1
    exact hsetEq.trans hIF
end HsVirial
