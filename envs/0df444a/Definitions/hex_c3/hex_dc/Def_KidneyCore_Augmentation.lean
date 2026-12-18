-- Prove2me | Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation
-- name    : KidneyCore_Augmentation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:41.003138+00:00
-- url     : https://prove2.me/theorems/c3dc036e-68f7-53c1-b82b-27a44624f7a0
-- title:
--   Designer donors, supplemented cores, and the minimum donor requirement
-- statement:
--   An augmentation adds finitely many designer-controlled altruistic donors, preserves every original compatibility arc and the cycle bound, and supplies every incoming arc to a new donor's dummy patient. A deviating coalition still exchanges only its members' original endowments, so the added donors are unavailable to deviations. `HasSupplementedCoreAtMost E d` means some stable augmented exchange uses at most $d$ donors; `IsDonorRequirement E d` says $d$ is the exact minimum. The analogous strong-core notions use weak blocks.
-- source:
--   arXiv:2602.10725v2, Definition 3

import Definitions.hex_fa.hex_e7.Def_KidneyCore_InStrongCore

namespace KidneyCore

/-- An extension by designer-owned altruistic donors. Original compatibilities are unchanged;
every arc into a new donor's dummy patient is present. -/
structure Augmentation {Org V D : Type*} (E : Economy Org V) where
  graph : CompatibilityGraph (V ⊕ D)
  same_bound : graph.cycleBound = E.graph.cycleBound
  extends_original : ∀ u v, graph.edge (Sum.inl u) (Sum.inl v) ↔ E.graph.edge u v
  dummy_target : ∀ x d, x ≠ Sum.inr d → graph.edge x (Sum.inr d)

/-- Utility in an augmented graph counts only original utility-bearing vertices. -/
noncomputable def augmentedUtility {Org V D : Type*} [Finite V]
    (E : Economy Org V) (A : Augmentation (D := D) E) (X : Exchange A.graph) (i : Org) : ℕ :=
  Nat.card {v : V // E.owner v = i ∧ E.utilityBearing v ∧ X.Covers (Sum.inl v)}

/-- A coalition block of an augmented exchange uses only the original endowments of its members;
the added donors are unavailable to the coalition. -/
def BlocksAugmented {Org V D : Type*} [Finite V] (E : Economy Org V)
    (A : Augmentation (D := D) E) (S : Set Org) (X : Exchange A.graph) : Prop :=
  S.Nonempty ∧ ∃ Y : Exchange E.graph, Y.UsesOnly E.owner S ∧
    ∀ i ∈ S, augmentedUtility E A X i < organizationUtility E Y i

/-- Supplemented-core stability in a fixed augmentation. -/
def InSupplementedCore {Org V D : Type*} [Finite V] (E : Economy Org V)
    (A : Augmentation (D := D) E) (X : Exchange A.graph) : Prop :=
  ¬ ∃ S : Set Org, BlocksAugmented E A S X

/-- A supplemented-core exchange using at most `d` designer donors. -/
def HasSupplementedCoreAtMost {Org V : Type*} [Finite V] (E : Economy Org V) (d : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ d ∧ ∃ A : Augmentation (D := Fin k) E,
    ∃ X : Exchange A.graph, InSupplementedCore E A X

/-- `d` is exactly the minimum donor budget admitting a supplemented-core exchange. -/
def IsDonorRequirement {Org V : Type*} [Finite V] (E : Economy Org V) (d : ℕ) : Prop :=
  HasSupplementedCoreAtMost E d ∧ ∀ k < d, ¬ HasSupplementedCoreAtMost E k

/-- Strong-core stability in an augmentation. -/
def InStrongSupplementedCore {Org V D : Type*} [Finite V] (E : Economy Org V)
    (A : Augmentation (D := D) E) (X : Exchange A.graph) : Prop :=
  ¬ ∃ S : Set Org, S.Nonempty ∧ ∃ Y : Exchange E.graph, Y.UsesOnly E.owner S ∧
    (∀ i ∈ S, augmentedUtility E A X i ≤ organizationUtility E Y i) ∧
    ∃ j ∈ S, augmentedUtility E A X j < organizationUtility E Y j

/-- A strong-core exchange using at most `d` designer donors. -/
def HasStrongSupplementedCoreAtMost {Org V : Type*} [Finite V]
    (E : Economy Org V) (d : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ d ∧ ∃ A : Augmentation (D := Fin k) E,
    ∃ X : Exchange A.graph, InStrongSupplementedCore E A X

/-- Exact strong-core donor requirement. -/
def IsStrongDonorRequirement {Org V : Type*} [Finite V]
    (E : Economy Org V) (d : ℕ) : Prop :=
  HasStrongSupplementedCoreAtMost E d ∧
    ∀ k < d, ¬ HasStrongSupplementedCoreAtMost E k

/-- The integer donor budget represented by the printed real quantity `C |V|`. -/
noncomputable def linearDonorBudget (C : ℝ) (m : ℕ) : ℕ :=
  Int.toNat ⌊C * (m : ℝ)⌋

end KidneyCore


