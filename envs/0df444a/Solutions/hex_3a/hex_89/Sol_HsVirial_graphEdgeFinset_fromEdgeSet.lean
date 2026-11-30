-- Prove2me | solution 1 for HsVirial.graphEdgeFinset_fromEdgeSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:22:12.865216+00:00
-- url     : https://prove2.me/submissions/ac1c3971-a423-424e-987f-a4b22b2caf95

import Definitions.hex_31.hex_4c.Def_NBCGraph
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Theorems.hex_bb.hex_78.Thm_HsVirial_edgeSet_fromEdgeSet_of_subset
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
omit [DecidableEq V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ G.edgeSet) :
    graphEdgeFinset (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))) = A := by
  apply Finset.coe_injective
  rw [coe_graphEdgeFinset, edgeSet_fromEdgeSet_of_subset hA]
end HsVirial
