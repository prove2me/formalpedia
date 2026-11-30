-- Prove2me | solution 1 for HsVirial.cycleEdgeFinset_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:38.625847+00:00
-- url     : https://prove2.me/submissions/a0551863-f906-4434-a1b8-acbb4e86bcb0

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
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
omit [Fintype V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) : (cycleEdgeFinset c).card = c.length := by
  have hcard : c.edges.toFinset.card = c.edges.length :=
    List.toFinset_card_of_nodup hc.isTrail.edges_nodup
  simpa [cycleEdgeFinset, Walk.length_edges] using hcard
end HsVirial
