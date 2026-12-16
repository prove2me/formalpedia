-- Prove2me | Definitions.hex_68.hex_e1.Def_P04BResult
-- name    : P04BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:01:54.316917+00:00
-- url     : https://prove2.me/theorems/68e1104f-f140-5485-b72f-ce91837404a9
-- title:
--   Adaptive prefix batches with a worst-case query budget
-- statement:
--   A batch consists of actual prefix lengths. Its response records the set of positive answers. All consistent response classes must be separated recursively with the remaining rounds and budget.
-- source:
--   P04, threshold oracle, 20261206.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace P04BResult

def allocationCapacity : Nat → Nat → Nat
  | 0, _ => 1
  | r + 1, q => (Finset.range (q + 1)).sup
      (fun b => (b + 1) * allocationCapacity r (q - b))

inductive BudgetVector : Nat → Nat → Type
  | done {q} : BudgetVector 0 q
  | spend {r q} (b : Fin (q + 1))
      (rest : BudgetVector r (q - b.val)) : BudgetVector (r + 1) q

def BudgetVector.product {r q : Nat} : BudgetVector r q → Nat
  | .done => 1
  | .spend b rest => (b.val + 1) * rest.product

def BudgetVector.total {r q : Nat} : BudgetVector r q → Nat
  | .done => 0
  | .spend b rest => b.val + rest.total

def BudgetVector.values {r q : Nat} : BudgetVector r q → List Nat
  | .done => []
  | .spend b rest => b.val :: rest.values

/-- A concrete prefix-existence oracle on finite positive sets. -/
def oracleExists {L : Nat} (S : Finset (Fin L → Bool))
    (x : Fin L → Bool) (k : Fin (L + 1)) : Prop :=
  ∃ y, y ∈ S ∧ ∀ i : Fin L, i.val < k.val → x i = y i

def thresholdAnswer (t k : Nat) : Bool := decide (k < t)

def thresholdBatchSupport {L b : Nat} (queries : Fin b → Fin (L + 1))
    (t : Fin (L + 1)) : Finset (Fin b) :=
  Finset.univ.filter fun i => (queries i).val < t.val

def thresholdBatchSupports {L b : Nat} (queries : Fin b → Fin (L + 1)) :
    Finset (Finset (Fin b)) :=
  Finset.univ.image (thresholdBatchSupport queries)


/-- A decision tree is successful precisely when each realized batch response
leads to a subtree distinguishing all the thresholds consistent with that response.
The choice of queries and of the next batch size may depend on earlier responses. -/
inductive Separates {L : ℕ} : ℕ → ℕ → Finset (Fin (L+1)) → Prop
  | leaf {r q} {S : Finset (Fin (L+1))} (h : S.card ≤ 1) : Separates r q S
  | batch {r q b} {S : Finset (Fin (L+1))} (hb : b ≤ q) (cuts : Fin b → Fin (L+1))
      (next : ∀ ans ∈ thresholdBatchSupports cuts,
        Separates r (q-b) (S.filter fun t => thresholdBatchSupport cuts t = ans)) :
      Separates (r+1) q S

def Exact : Prop :=
  (∀ (L : ℕ) (x : Fin L → Bool) (S : Finset (Fin L → Bool)), x ∉ S →
    ∃ t : Fin (L+1), ∀ k, oracleExists S x k ↔ k.val < t.val) ∧
  (∀ L (t : Fin (L + 1)), ∃ x : Fin L → Bool, ∃ S : Finset (Fin L → Bool),
      x ∉ S ∧ ∀ k : Fin (L + 1), oracleExists S x k ↔ k.val < t.val) ∧
  (∀ L r q (S : Finset (Fin (L+1))), Separates r q S → S.card ≤ allocationCapacity r q) ∧
  (∀ L r q (S : Finset (Fin (L+1))) a, (∀ t ∈ S, a ≤ t.val ∧ t.val < a+allocationCapacity r q) →
    Separates r q S) ∧
  (∀ r q (xs : List ℕ), xs.length = r → xs.sum ≤ q →
      (xs.map (fun v => v+1)).prod ≤ allocationCapacity r q) ∧
  (∀ r q, ∃ xs : List ℕ, xs.length = r ∧ xs.sum ≤ q ∧
      (xs.map (fun v => v+1)).prod = allocationCapacity r q ∧
      ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b+1)
end P04BResult


