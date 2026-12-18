-- Prove2me | Definitions.hex_ee.hex_7d.Def_KidneyCore_IsBinaryAssignmentValuation
-- name    : KidneyCore_IsBinaryAssignmentValuation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:29:36.935241+00:00
-- url     : https://prove2.me/theorems/ee7d32de-43f2-5b23-b10e-878c31456507
-- title:
--   Binary assignment valuations
-- statement:
--   A valuation is binary assignment when there is one finite position set and a 0-1 acceptability relation such that every bundle's value is exactly the maximum cardinality of a matching between goods in the bundle and positions. Maximum cardinality includes both an attainable matching and the impossibility of one larger matching.
-- source:
--   arXiv:2602.10725v2, Definition 9

import Definitions.hex_84.hex_c4.Def_KidneyCore_InGoodsWeakCore

namespace KidneyCore

/-- There is a matching of size `k` between goods in `X` and positions along the acceptability
relation. -/
def HasAssignmentMatchingSize {Good : Type*} [DecidableEq Good] {r : ℕ}
    (accept : Good → Fin r → Prop) (X : Finset Good) (k : ℕ) : Prop :=
  ∃ goods : Fin k → Good, ∃ positions : Fin k → Fin r,
    Function.Injective goods ∧ Function.Injective positions ∧
    (∀ j, goods j ∈ X) ∧ ∀ j, accept (goods j) (positions j)

/-- `k` is the maximum matching size for a bundle. -/
def IsMaximumAssignmentSize {Good : Type*} [DecidableEq Good] {r : ℕ}
    (accept : Good → Fin r → Prop) (X : Finset Good) (k : ℕ) : Prop :=
  HasAssignmentMatchingSize accept X k ∧ ¬ HasAssignmentMatchingSize accept X (k + 1)

/-- A binary assignment valuation: for one finite position set and a 0-1 acceptability relation,
the value of every bundle is its maximum matching cardinality. -/
def IsBinaryAssignmentValuation {Good : Type*} [DecidableEq Good]
    (v : Finset Good → ℕ) : Prop :=
  ∃ r : ℕ, ∃ accept : Good → Fin r → Prop,
    ∀ X, IsMaximumAssignmentSize accept X (v X)

/-- A matching of size at least `k` in a bipartite graph. -/
def HasBipartiteMatchingSizeAtLeast {L R : Type*} (edge : L → R → Prop) (k : ℕ) : Prop :=
  ∃ left : Fin k → L, ∃ right : Fin k → R,
    Function.Injective left ∧ Function.Injective right ∧ ∀ j, edge (left j) (right j)

end KidneyCore


