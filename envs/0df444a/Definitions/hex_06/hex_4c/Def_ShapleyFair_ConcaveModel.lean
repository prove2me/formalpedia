-- Prove2me | Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel
-- name    : ShapleyFair_ConcaveModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:06.810749+00:00
-- url     : https://prove2.me/theorems/064c6b4f-a830-5e88-897b-59fca6f58cde
-- title:
--   Concave instances, welfare selections, and expected temporary bundles
-- statement:
--   A Section 3 instance has concave, coordinatewise non-decreasing, continuous valuations on the bundle cube. A welfare selection fixes one full-resource welfare-maximizing allocation for every nonempty coalition. The temporary bundle of an arriving agent is its bundle in that coalition optimum, and the expected temporary bundle is its uniform average over arrival orders.
-- source:
--   arXiv:2606.16743v1, Section 3 standing assumption and Section 3.1, pp. 8-9

import Definitions.hex_a0.hex_d0.Def_ShapleyFair_Model

noncomputable section

open scoped BigOperators

namespace ShapleyFair

def bundleCube (m : ℕ) : Set (Bundle m) := Set.Icc 0 1

/-- The standing assumptions of Section 3 and Appendix A. -/
def IsConcaveInstance {n m : ℕ} (I : Instance n m) : Prop :=
  I.Valid ∧ ∀ i,
    ConcaveOn ℝ (bundleCube m) (I.value i) ∧
    MonotoneOn (I.value i) (bundleCube m) ∧
    ContinuousOn (I.value i) (bundleCube m)

def IsContinuousInstance {n m : ℕ} (I : Instance n m) : Prop :=
  I.Valid ∧ ∀ i, ContinuousOn (I.value i) (bundleCube m)

/-- A split of exactly `y` among `S`; coordinates outside `S` are set to zero. -/
def IsCoalitionAllocation {n m : ℕ} (S : Finset (Fin n)) (y : Bundle m)
    (z : Allocation n m) : Prop :=
  (∀ i ∈ S, InCube (z i)) ∧
  (∀ i, i ∉ S → z i = 0) ∧
  ∀ e, ∑ i ∈ S, z i e = y e

def IsWelfareMaximizer {n m : ℕ} (I : Instance n m) (S : Finset (Fin n))
    (z : Allocation n m) : Prop :=
  IsCoalitionAllocation S (fullBundle m) z ∧
    ∑ i ∈ S, I.value i (z i) = coalitionValue I S

/-- Footnote 1: one fixed welfare-maximizing allocation for every nonempty coalition. -/
def IsWelfareSelection {n m : ℕ} (I : Instance n m)
    (X : Finset (Fin n) → Allocation n m) : Prop :=
  ∀ S, S.Nonempty → IsWelfareMaximizer I S (X S)

def temporaryBundle {n m : ℕ} (X : Finset (Fin n) → Allocation n m)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : Bundle m :=
  X (insert i (predecessors π i)) i

/-- The centroid of the temporary bundles. -/
def expectedTemporary {n m : ℕ} (X : Finset (Fin n) → Allocation n m)
    (i : Fin n) : Bundle m := fun e =>
  (∑ π : Equiv.Perm (Fin n), temporaryBundle X π i e) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

end ShapleyFair


