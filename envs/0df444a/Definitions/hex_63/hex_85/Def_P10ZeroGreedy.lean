-- Prove2me | Definitions.hex_63.hex_85.Def_P10ZeroGreedy
-- name    : P10ZeroGreedy
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T22:43:24.204862+00:00
-- url     : https://prove2.me/theorems/6385f262-0c4e-5c4e-8b35-93f383e011d7
-- title:
--   Zero-restriction search for a fixed-size set
-- statement:
--   Let $A$ be a finite family of subsets of $\{0,\ldots,n-1\}$ and let $\delta$ be a target size. A search state records available variables $U$ and variables $R$ already found to be unavoidable. On processing a variable $i$, the algorithm removes $i$ from $U$ if some member of $A$ of size $\delta$ remains contained in $U\setminus\{i\}$; otherwise it records $i$ in $R$. The counted run performs these steps in the supplied order and records one candidate-existence query per variable.
-- source:
--   P10 low-degree sparse-FBDD research, zero-only support self-reduction. Related bounded-residue existence criterion: https://prove2.me/theorems/e0362792-b548-594a-83de-25b1bd863b07 .

import Definitions.hex_84.hex_e4.Def_P10SparseResult
import Mathlib.Data.List.FinRange

@[expose] public section

namespace P10ZeroGreedy

/-- Terms of exact size δ contained in the variables still available. -/
def degreeCandidates {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ)
    (U : Finset (Fin n)) : SparseBDD.Support n :=
  A.filter (fun T => T.card = δ ∧ T ⊆ U)

/-- Fix one variable to zero if at least one compatible candidate survives;
otherwise retain it and record that it is forced. -/
def zeroStepState {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ)
    (U R : Finset (Fin n)) (i : Fin n) : Finset (Fin n) × Finset (Fin n) :=
  if (degreeCandidates A δ (U.erase i)).Nonempty then
    (U.erase i, R) else (U, insert i R)

/-- Process the supplied variables in order. -/
def zeroRunState {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ) :
    List (Fin n) → Finset (Fin n) × Finset (Fin n) →
      Finset (Fin n) × Finset (Fin n)
  | [], q => q
  | i :: rest, q =>
      zeroRunState A δ rest (zeroStepState A δ q.1 q.2 i)

/-- The same run with a counter for candidate-existence queries. -/
def zeroRunCount {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ) :
    List (Fin n) → Finset (Fin n) × Finset (Fin n) →
      (Finset (Fin n) × Finset (Fin n)) × ℕ
  | [], q => (q, 0)
  | i :: rest, q =>
      let result := zeroRunCount A δ rest (zeroStepState A δ q.1 q.2 i)
      (result.1, result.2 + 1)

/-- Every candidate contains the recorded forced variables. -/
def candidateInvariant {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ)
    (U R : Finset (Fin n)) : Prop :=
  (degreeCandidates A δ U).Nonempty ∧
    ∀ T ∈ degreeCandidates A δ U, R ⊆ T

end P10ZeroGreedy


