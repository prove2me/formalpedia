-- Prove2me | Definitions.hex_d6.hex_2b.Def_P06_MarkedSeparatorConverseModel
-- name    : P06_MarkedSeparatorConverseModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:29:36.808904+00:00
-- url     : https://prove2.me/theorems/d62b7654-8ed0-5267-9f79-09fc02e30721
-- title:
--   Balanced separations for every marked subset
-- statement:
--   A uniform bound on vertex separators balancing every marked subset of a finite simple graph, and its implication for finite tree decompositions.
-- source:
--   Recursive boundary-bag construction using marked separators and finite tree gluing.

import Definitions.hex_99.hex_d6.Def_P06_GTreeBalancedSeparatorModel

namespace TreewidthEncoding.MarkedConverse

universe u

/-- Every marked subset has its own separation of the whole graph. -/
def Balanced {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ U : Finset V, ∃ L S R : Finset V,
    Disjoint L S ∧ Disjoint L R ∧ Disjoint S R ∧
    L ∪ S ∪ R = Finset.univ ∧ (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) ∧
    3 * (L ∩ U).card ≤ 2 * U.card ∧ 3 * (R ∩ U).card ≤ 2 * U.card ∧ S.card ≤ s

def Statement : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : ℕ),
    Balanced G s → ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (D : FiniteTreeDecomposition G T), D.width ≤ 4*s

end TreewidthEncoding.MarkedConverse


