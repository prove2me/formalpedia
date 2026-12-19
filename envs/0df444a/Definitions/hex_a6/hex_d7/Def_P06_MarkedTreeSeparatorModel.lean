-- Prove2me | Definitions.hex_a6.hex_d7.Def_P06_MarkedTreeSeparatorModel
-- name    : P06_MarkedTreeSeparatorModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:03:42.386359+00:00
-- url     : https://prove2.me/theorems/a6d7527d-8202-53b5-b05a-fa44f9073b5d
-- title:
--   Separating a finite graph while balancing marked vertices
-- statement:
--   A statement about an arbitrary marked subset of the vertices of a graph equipped with a finite tree decomposition. The separator must be one of the decomposition bags.
-- source:
--   Marked-vertex version of the finite tree-decomposition separator argument. The proof assigns unit weight to each marked vertex and zero to all other vertices.

import Definitions.hex_99.hex_d6.Def_P06_GTreeBalancedSeparatorModel

namespace MarkedTreeSeparator

universe u v

/-- Balance the marked vertices while separating the whole graph. -/
def Statement : Prop :=
  ∀ {V : Type u} {T : Type v} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    (G : SimpleGraph V) (D : TreewidthEncoding.FiniteTreeDecomposition G T) (A : Finset V),
    ∃ root : T, ∃ L R : Finset V,
      Disjoint L (D.bags root) ∧ Disjoint L R ∧
      Disjoint (D.bags root) R ∧
      L ∪ D.bags root ∪ R = Finset.univ ∧
      (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) ∧
      3 * (L ∩ A).card ≤ 2 * A.card ∧
      3 * (R ∩ A).card ≤ 2 * A.card ∧
      (D.bags root).card ≤ D.width + 1

end MarkedTreeSeparator


