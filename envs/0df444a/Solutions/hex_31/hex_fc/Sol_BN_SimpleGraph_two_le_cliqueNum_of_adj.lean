-- Prove2me | solution 1 for BN.SimpleGraph.two_le_cliqueNum_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:20:06.158282+00:00
-- url     : https://prove2.me/submissions/0e4a6c1e-fa0a-4d4e-8ca8-0ae31bb9aa26

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph

set_option autoImplicit true
open BN
variable {V : Type*}
open BN.SimpleGraph
variable [Finite V]
namespace BN.SimpleGraph
theorem _root_.solution (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) :
    2 ≤ G.cliqueNum := by
  classical
  have hc : G.IsClique (↑({u, v} : Finset V) : Set V) :=
    by simpa using G.isClique_pair.mpr (fun _ ↦ huv)
  simpa [huv.ne] using hc.card_le_cliqueNum
end BN.SimpleGraph
