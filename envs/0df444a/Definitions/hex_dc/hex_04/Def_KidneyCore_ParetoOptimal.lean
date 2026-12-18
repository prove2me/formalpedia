-- Prove2me | Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal
-- name    : KidneyCore_ParetoOptimal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:29.708828+00:00
-- url     : https://prove2.me/theorems/dc043592-b072-54a6-b868-def4e4f38961
-- title:
--   Pareto optimality in one fixed augmented compatibility graph
-- statement:
--   An augmented exchange is Pareto optimal when no other feasible exchange in the same graph with the same added donor set weakly raises every organization's utility and strictly raises one. The bounded supplemented-core predicate requires stability and Pareto optimality of the same witness without additional donors. `HasChargedSupplementedCore` (used by Remark 3) asks for a supplemented-core exchange whose used donors can be charged to organizations sharing their cycle, within per-organization caps.
-- source:
--   arXiv:2602.10725v2, Definition 4

import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation

namespace KidneyCore

/-- Pareto optimality among exchanges in the same augmented compatibility graph. -/
def ParetoOptimal {Org V D : Type*} [Finite Org] [Finite V]
    (E : Economy Org V) (A : Augmentation (D := D) E) (X : Exchange A.graph) : Prop :=
  ¬ ∃ Y : Exchange A.graph,
    (∀ i, augmentedUtility E A X i ≤ augmentedUtility E A Y i) ∧
    ∃ j, augmentedUtility E A X j < augmentedUtility E A Y j

/-- A Pareto-optimal supplemented-core exchange using at most `d` donors, with Pareto comparison
made in the very same augmented graph. -/
def HasParetoSupplementedCoreAtMost {Org V : Type*} [Finite Org] [Finite V]
    (E : Economy Org V) (d : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ d ∧ ∃ A : Augmentation (D := Fin k) E,
    ∃ X : Exchange A.graph, InSupplementedCore E A X ∧ ParetoOptimal E A X

/-- A supplemented-core exchange using at most `d` donors, with each used new donor charged to an
organization whose utility-bearing vertex lies on the donor's cycle, and at most `cap i` used
donors charged to organization `i`. -/
def HasChargedSupplementedCore {Org V : Type*} [Finite Org] [Finite V]
    (E : Economy Org V) (d : ℕ) (cap : Org → ℕ) : Prop :=
  ∃ k : ℕ, k ≤ d ∧ ∃ A : Augmentation (D := Fin k) E,
    ∃ X : Exchange A.graph, ∃ charge : Fin k → Org,
      InSupplementedCore E A X ∧
      (∀ a, X.Covers (Sum.inr a) → ∃ v : V,
        E.owner v = charge a ∧ E.utilityBearing v ∧
          ∃ c ∈ X.cycles, c.Covers (Sum.inr a) ∧ c.Covers (Sum.inl v)) ∧
      ∀ i, Nat.card {a : Fin k // charge a = i ∧ X.Covers (Sum.inr a)} ≤ cap i

end KidneyCore


