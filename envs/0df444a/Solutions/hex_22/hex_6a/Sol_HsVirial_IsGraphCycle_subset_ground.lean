-- Prove2me | solution 1 for HsVirial.IsGraphCycle.subset_ground
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:56.90344+00:00
-- url     : https://prove2.me/submissions/66bf5b0f-73da-4014-b123-e7f5a26be453

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_e5.hex_96.Thm_HsVirial_walkEdgeFinset_subset_graphEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace HsVirial
namespace IsGraphCycle
theorem _root_.solution {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsGraphCycle G C) : C ⊆ graphEdgeFinset G := by
  rcases hC with ⟨v, c, hc, rfl⟩
  exact walkEdgeFinset_subset_graphEdgeFinset
end IsGraphCycle
end HsVirial
