-- Prove2me | Definitions.hex_35.hex_76.Def_DistPrefMarket_FiniteMatroid
-- name    : DistPrefMarket_FiniteMatroid
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:18.533657+00:00
-- url     : https://prove2.me/theorems/35768cb8-65c4-5002-b8bf-0b65d5e81c1b
-- title:
--   Finite matroids, rank, greedy bases, quotients, and rank-one quotients
-- statement:
--   A finite matroid is given by its finite ground set and independent sets satisfying nonemptiness, heredity, and augmentation. The module defines rank as the largest independent-subset cardinality, bases, the priority greedy basis, the quotient inequality of Appendix A, and rank-one quotients.
--
--   **Formalization Note** Empty ground sets are allowed. The quotient inequality uses natural-number subtraction only after subset inclusion, where rank monotonicity makes it the ordinary nonnegative difference.
--
--   Differences from the source:
--   - generalization: the matroid ground set is an explicit finite subset of a finite carrier; the source is recovered by taking the ground set to be the whole carrier.
-- source:
--   Echenique, Mekonnen and Yenmez, arXiv:2602.08035v3, Appendix A, pp. 38–40

import Mathlib
import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- A finite matroid in the paper's independent-set presentation. Empty ground sets are
allowed; no nonempty-ground-set condition is bundled. -/
structure FiniteMatroid (E : Type*) [Fintype E] [DecidableEq E] where
  ground : Finset E
  Indep : Finset E → Prop
  empty_indep : Indep ∅
  subset_ground : ∀ {I}, Indep I → I ⊆ ground
  hereditary : ∀ {I J}, Indep J → I ⊆ J → Indep I
  augmentation : ∀ {I J}, Indep I → Indep J → I.card < J.card →
    ∃ e ∈ J \ I, Indep (insert e I)

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The matroid rank of a subset: the maximum cardinality of an independent subset. -/
noncomputable def matroidRank (M : FiniteMatroid E) (A : Finset E) : ℕ := by
  classical
  exact (A.powerset.filter M.Indep).sup Finset.card

def IsBasis (M : FiniteMatroid E) (B : Finset E) : Prop :=
  M.Indep B ∧ ∀ e ∈ M.ground \ B, ¬ M.Indep (insert e B)

/-- The standard priority greedy algorithm on a matroid. -/
noncomputable def greedyBasis (M : FiniteMatroid E) (π : LinearOrder E) : Finset E := by
  classical
  exact (priorityList π M.ground).foldl
    (fun I e => if M.Indep (insert e I) then insert e I else I) ∅

/-- Appendix A, equation (2): `Mc` is a quotient of `Md`. -/
def IsMatroidQuotient (Mc Md : FiniteMatroid E) : Prop :=
  Mc.ground = Md.ground ∧
    ∀ A B, A ⊆ B → B ⊆ Mc.ground →
      matroidRank Mc B - matroidRank Mc A ≤
        matroidRank Md B - matroidRank Md A

/-- A rank-one quotient: quotient plus a one-unit difference of ground-set ranks. -/
def IsRankOneQuotient (Mc Md : FiniteMatroid E) : Prop :=
  IsMatroidQuotient Mc Md ∧
    matroidRank Md Md.ground = matroidRank Mc Mc.ground + 1

end DistPrefMarket


