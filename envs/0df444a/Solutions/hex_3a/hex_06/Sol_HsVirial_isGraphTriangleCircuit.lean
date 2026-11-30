-- Prove2me | solution 1 for HsVirial.isGraphTriangleCircuit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:24.402886+00:00
-- url     : https://prove2.me/submissions/34bf6415-d91e-4975-89b0-cef42d284e9d

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Theorems.hex_1b.hex_a8.Thm_HsVirial_isGraphForest_of_card_le_two
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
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
    {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habG : s(a, b) ∈ G.edgeSet)
    (hacG : s(a, c) ∈ G.edgeSet)
    (hbcG : s(b, c) ∈ G.edgeSet) :
    IsGraphCircuit G {s(a, b), s(a, c), s(b, c)} := by
  let C : Finset (Sym2 V) := {s(a, b), s(a, c), s(b, c)}
  have hCground : C ⊆ graphEdgeFinset G := by
    intro e he
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_graphEdgeFinset.mpr habG
    · exact mem_graphEdgeFinset.mpr hacG
    · exact mem_graphEdgeFinset.mpr hbcG
  have hCcard : C.card = 3 := by
    simp [C, hab, hac, hbc]
  have hnotforest : ¬IsGraphForest G C := by
    intro hforest
    let H := SimpleGraph.fromEdgeSet (C : Set (Sym2 V))
    have habH : H.Adj a b := by
      rw [SimpleGraph.fromEdgeSet_adj]
      constructor
      · simp [C]
      · exact hab
    have hbcH : H.Adj b c := by
      rw [SimpleGraph.fromEdgeSet_adj]
      constructor
      · simp [C]
      · exact hbc
    have hcaH : H.Adj c a := by
      rw [SimpleGraph.fromEdgeSet_adj]
      constructor
      · simp [C]
      · exact hac.symm
    let pbc : H.Walk b c := Walk.cons hbcH Walk.nil
    have hpbc : pbc.IsPath := by
      apply Walk.IsPath.cons Walk.IsPath.nil
      simp [hbc]
    let p : H.Walk b a := pbc.concat hcaH
    have hp : p.IsPath := by
      apply Walk.IsPath.concat hpbc
      simp [pbc, hab, hac]
    let cyc : H.Walk a a := Walk.cons habH p
    have hcyc : cyc.IsCycle := by
      apply (Walk.cons_isCycle_iff p habH).mpr
      refine ⟨hp, ?_⟩
      simp [p, pbc, hab, hac, hbc]
    exact hforest.2 cyc hcyc
  refine ⟨?_, hnotforest, ?_⟩
  · simpa [C] using hCground
  · intro e he
    apply isGraphForest_of_card_le_two
    · intro f hf
      exact hCground (Finset.mem_of_mem_erase hf)
    · have heC : e ∈ C := by simpa [C] using he
      rw [Finset.card_erase_of_mem heC, hCcard]
end HsVirial
