-- Prove2me | solution 1 for HsVirial.isGraphForest_of_card_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:45.606728+00:00
-- url     : https://prove2.me/submissions/406b0627-2e1e-4880-b482-8557bce348f6

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_18.hex_6f.Thm_HsVirial_cycleEdgeFinset_card
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : A ⊆ graphEdgeFinset G) (hcard : A.card ≤ 2) :
    IsGraphForest G A := by
  refine ⟨?_, ?_⟩
  · intro e he
    exact mem_graphEdgeFinset.mp (hA he)
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
  intro n hn hcontained
  obtain ⟨v, c, hc, hlen⟩ :=
    (SimpleGraph.cycleGraph_isContained_iff hn).mp hcontained
  have hsub : cycleEdgeFinset c ⊆ A := by
    intro e he
    have he' : e ∈ (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).edgeSet := by
      apply c.edges_subset_edgeSet
      simpa [cycleEdgeFinset] using he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
    exact he'.1
  have hcard' := Finset.card_le_card hsub
  rw [cycleEdgeFinset_card hc, hlen] at hcard'
  omega
end HsVirial
