-- Prove2me | solution 1 for HsVirial.graphEdgeLT_not_graphEdgeLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:09.955699+00:00
-- url     : https://prove2.me/submissions/84a4fdce-d29c-4a4d-93fa-9bbe7b693ff2

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_2a.hex_71.Thm_HsVirial_graphEdgeLT_iff

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [Fintype V] [DecidableEq V]
namespace HsVirial
theorem _root_.solution {a b : Sym2 V} (h : graphEdgeLT a b) :
    ¬graphEdgeLE b a := by
  exact (graphEdgeLT_iff.mp h).2
end HsVirial
