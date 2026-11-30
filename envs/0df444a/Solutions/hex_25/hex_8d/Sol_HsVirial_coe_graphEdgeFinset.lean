-- Prove2me | solution 1 for HsVirial.coe_graphEdgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:17:16.120126+00:00
-- url     : https://prove2.me/submissions/8ba8aea9-7fa8-4052-8078-5ef1b16d2db9

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V]
namespace HsVirial
theorem _root_.solution (G : SimpleGraph V) :
    (graphEdgeFinset G : Set (Sym2 V)) = G.edgeSet := by
  ext e
  simp
end HsVirial
