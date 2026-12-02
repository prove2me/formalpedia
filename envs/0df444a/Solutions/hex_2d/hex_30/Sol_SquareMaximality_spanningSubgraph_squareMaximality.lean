-- Prove2me | solution 1 for SquareMaximality.spanningSubgraph_squareMaximality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:28:04.800317+00:00
-- url     : https://prove2.me/submissions/6ed77c77-ef04-4544-99c6-f3f94b4f3d85

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Theorems.hex_09.hex_bd.Thm_SquareMaximality_paper_spanningSubgraph_squareMaximality


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE
namespace SquareMaximality
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G ≤ tauRect n n :=
  paper_spanningSubgraph_squareMaximality
    hn S hcard G hG
end SquareMaximality
