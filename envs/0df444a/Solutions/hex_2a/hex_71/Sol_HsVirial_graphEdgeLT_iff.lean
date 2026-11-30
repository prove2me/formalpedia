-- Prove2me | solution 1 for HsVirial.graphEdgeLT_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:41.299373+00:00
-- url     : https://prove2.me/submissions/9821ac56-5360-459c-b0b1-a12ed2bca43e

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
variable [LinearOrder (Sym2 V)]
omit [Fintype V] [DecidableEq V]
namespace HsVirial
theorem _root_.solution {a b : Sym2 V} :
    graphEdgeLT a b ↔ graphEdgeLE a b ∧ ¬graphEdgeLE b a := by
  simpa [graphEdgeLE, graphEdgeLT] using
    ((inferInstance : LinearOrder (Sym2 V)).toPartialOrder.toPreorder.lt_iff_le_not_ge a b)
end HsVirial
