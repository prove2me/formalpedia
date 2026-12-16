-- Prove2me | Definitions.hex_82.hex_31.Def_P06ChainsResult
-- name    : P06ChainsResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:48:26.207911+00:00
-- url     : https://prove2.me/theorems/8231c589-e15e-5e23-9626-0463f8238d18
-- title:
--   Independent prefix allocations and universal concavity
-- statement:
--   The independent chains are a finite set of integer labels. Each chosen prefix has its own length and arbitrary real value. Budgets count selected chain vertices; an always-included root would shift all budgets by one.
-- source:
--   P06, independent chains, 12 December 2026, 18:32 and 18:42 UTC.

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Bounds.Defs

namespace ChainStride
open Finset
/-- Length cap L; a positive stride q. Endpoints of arbitrary feasible
allocations have an intermediate allocation of at least the average value.
Applied to endpoint optimizers this is concavity for the optimal value. -/
def Universal (L q : ℕ) : Prop :=
  0 < q ∧ ∀ (I : Finset ℕ) (len : ℕ → ℕ) (f : ℕ → ℕ → ℝ),
  (∀ i ∈ I, len i ≤ L) → ∀ x y : ℕ → ℕ,
  (∀ i ∈ I, x i ≤ len i) → (∀ i ∈ I, y i ≤ len i) →
  (∑ i ∈ I, y i) = (∑ i ∈ I, x i) + 2*q →
  ∃ z : ℕ → ℕ, (∀ i ∈ I, z i ≤ len i) ∧
    (∑ i ∈ I, z i) = (∑ i ∈ I, x i) + q ∧
    (∑ i ∈ I, f i (x i)) + (∑ i ∈ I, f i (y i)) ≤ 2 * ∑ i ∈ I, f i (z i)

def period (L : ℕ) := (range L).lcm Nat.succ
end ChainStride


