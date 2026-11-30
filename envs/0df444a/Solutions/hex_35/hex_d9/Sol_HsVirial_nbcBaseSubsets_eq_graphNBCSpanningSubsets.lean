-- Prove2me | solution 1 for HsVirial.nbcBaseSubsets_eq_graphNBCSpanningSubsets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:44.173574+00:00
-- url     : https://prove2.me/submissions/46fdb3bf-c3ff-46c7-8788-39a964bc0380

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_55.hex_fb.Thm_HsVirial_graph_nbcBad_iff_generic_nbcBad
import Theorems.hex_65.hex_7d.Thm_HsVirial_spanningSubsets_eq_graphSpanningSubsets
attribute [local simp] HsVirial.mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local norm_cast] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.mem_cycleEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {M : Matroid (Sym2 V)}
    (hground : M.E = G.edgeSet)
    (hspanning : ∀ (A : Finset (Sym2 V)),
      A ⊆ graphEdgeFinset G →
        (M.Spanning (A : Set (Sym2 V)) ↔ IsGraphSpanning G A))
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    nbcBaseSubsets M = graphNBCSpanningSubsets G := by
  classical
  have hspan := spanningSubsets_eq_graphSpanningSubsets hground hspanning
  ext A
  rw [nbcBaseSubsets, graphNBCSpanningSubsets]
  simp only [Finset.mem_filter]
  rw [hspan]
  rw [graph_nbcBad_iff_generic_nbcBad hground hcircuits]
  simp [IsGraphNBCBad]
end HsVirial
