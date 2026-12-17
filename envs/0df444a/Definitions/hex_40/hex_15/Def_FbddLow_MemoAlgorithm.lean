-- Prove2me | Definitions.hex_40.hex_15.Def_FbddLow_MemoAlgorithm
-- name    : FbddLow_MemoAlgorithm
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T01:33:44.246177+00:00
-- url     : https://prove2.me/theorems/4015284c-65cd-5b9a-8954-098938551778
-- title:
--   Materialized-table bounded sparse search and greedy support extraction
-- statement:
--   Builds paired memoized tables for two DAGs at a zero restriction, degree cutoff d, and modulus p; detects nonzero exact-degree residue cells, enumerates bounded moduli p=1 through cap and degrees 0 through d, and selects the least surviving degree. It then performs the zero-only variable self-reduction and returns the indicator of the resulting support, or none if no degree survives. These are executable definitions; this module's own source supplies no trace cost claim.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_6b.hex_49.Def_FbddLow_MemoTable
import Definitions.hex_54.hex_d0.Def_FbddLow_NatTable
import Definitions.hex_d7.hex_3e.Def_FbddLow_Oracle
import Definitions.hex_84.hex_92.Def_FbddLow_GreedyFromPublic

@[expose] public section

namespace FbddLow

/-- Both DAG tables for one zero-restriction, degree cutoff, and modulus.
The pair is materialized once and then shared by all degree/residue queries. -/
def memoPairTables {n s m : ℕ} (D : SparseBDD.Dag n s)
    (G : SparseBDD.Dag n m) (Z : Finset (Fin n)) (d p : ℕ)
    [NeZero p] : MemoLayer × MemoLayer :=
  (memoLayersNat (d := d) (p := p) D Z s,
    memoLayersNat (d := d) (p := p) G Z m)

/-- One exact-degree difference cell in the materialized pair table. -/
def memoPairCell {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (T : MemoLayer × MemoLayer) (δ : Fin (d + 1)) (r : Fin p) : SparseBDD.F :=
  memoGetNat T.1 D.root δ r + memoGetNat T.2 G.root δ r

/-- Enumerate every residue cell of one exact degree using the actual arrays. -/
def memoExactResidues {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (T : MemoLayer × MemoLayer) (δ : Fin (d + 1)) : Finset (Fin p) :=
    Finset.univ.filter (fun r =>
    decide (memoPairCell D G T δ r ≠ 0))

/-- Exact-degree bounded-modulus detector for one zero restriction. -/
def memoExactAt {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (T : MemoLayer × MemoLayer) (δ : Fin (d + 1)) : Bool :=
  decide (memoExactResidues (p := p) D G T δ).Nonempty





/-- Enumerate all exact degrees at one modulus. The pair of arrays is built
once outside the filter and then queried at every degree and residue. -/
def memoScanDegreesAtModulus {n s m d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) : List ℕ :=
  let T := memoPairTables D G Z d p
  (List.range (d + 1)).filter fun δ =>
    if hδ : δ ≤ d then
      memoExactAt (d := d) (p := p) D G T ⟨δ, by omega⟩
    else false



/-- Finite p=1..cap enumeration, returning exactly the `(modulus,degree)`
pairs whose materialized residue table has a nonzero cell. -/
def memoEnumerateBounded {n s m d cap : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) : List (ℕ × ℕ) :=
  (List.range cap).flatMap fun q =>
    let p := q + 1
    (memoScanDegreesAtModulus (d := d) (p := p) D G Z).map fun δ => (p, δ)





/-- Choose the lowest degree appearing in the fully materialized bounded
modulus scan. -/
def memoLeastDegree {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) : Option ℕ :=
  (memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S)
    D G ∅).map Prod.snd |>.min?





/-- Membership scan for one exact degree in the finite enumerated output. -/
def memoDegreeHit {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (Z : Finset (Fin n)) (δ : ℕ) : Bool :=
  (memoEnumerateBounded (d := d) (cap := SparseBDD.cap n S) D G Z).any
    (fun pair => decide (pair.2 = δ))



/-- One deterministic zero-only greedy step driven by the bounded array scan. -/
def memoZeroStepState {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (δ : ℕ) (U R : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n) × Finset (Fin n) :=
  if memoDegreeHit (d := d) (S := S) D G
      (Finset.univ \ (U.erase i)) δ then
    (U.erase i, R) else (U, insert i R)



/-- Execute the array-backed zero-only step over a variable order. -/
def memoZeroRunState {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m)
    (δ : ℕ) :
    List (Fin n) → Finset (Fin n) × Finset (Fin n) →
      Finset (Fin n) × Finset (Fin n)
  | [], q => q
  | i :: rest, q =>
      memoZeroRunState (d := d) (S := S) D G δ rest
        (memoZeroStepState (d := d) (S := S) D G δ q.1 q.2 i)



/-- Candidate support returned by the executable finite-table greedy scan. -/
def memoGreedySupport {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) (δ : ℕ) :
    Finset (Fin n) :=
  (memoZeroRunState (d := d) (S := S) D G δ
    (List.finRange n) (Finset.univ, ∅)).1



/-- Full bounded-sparse algorithm: enumerate every `p=1..cap`, every residue,
and every exact degree up to d; choose the least surviving degree, then run
the array-backed zero-only variable self-reduction. -/
def memoAlgorithm {n s m d S : ℕ}
    (D : SparseBDD.Dag n s) (G : SparseBDD.Dag n m) :
    Option (SparseBDD.X n) :=
  match memoLeastDegree (d := d) (S := S) D G with
  | none => none
  | some δ => some (indicator (memoGreedySupport (d := d) (S := S) D G δ))































end FbddLow


