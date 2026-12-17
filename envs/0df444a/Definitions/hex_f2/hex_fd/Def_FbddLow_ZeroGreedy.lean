-- Prove2me | Definitions.hex_f2.hex_fd.Def_FbddLow_ZeroGreedy
-- name    : FbddLow_ZeroGreedy
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T00:53:20.067977+00:00
-- url     : https://prove2.me/theorems/f2fdfd08-0d2a-54bc-a44e-bb94e5342add
-- title:
--   Zero-restriction greedy search state
-- statement:
--   For a finite ANF support $A$, target degree $\delta$, available variables $U$, selected variables $R$, and variable $i$, the update removes $i$ from $U$ if a degree-$\delta$ support term still fits inside $U\setminus\{i\}$; otherwise it keeps $U$ and inserts $i$ into $R$. Iterating this update over a list defines the greedy state evolution. This module defines the transition, not its correctness or running time.
-- source:
--   Original P10 low-degree sparse-FBDD formalization using the public SparseBDD model https://prove2.me/definitions/84e421ab-4c17-590e-adbe-adf1cfc4211c .

import Definitions.hex_23.hex_31.Def_FbddLow_Proof

@[expose] public section

namespace FbddLow

def zeroStepState {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ)
    (U R : Finset (Fin n)) (i : Fin n) : Finset (Fin n) × Finset (Fin n) :=
  if (degreeCandidates A δ (U.erase i)).Nonempty then
    (U.erase i, R) else (U, insert i R)

def zeroRunState {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ) :
    List (Fin n) → Finset (Fin n) × Finset (Fin n) →
      Finset (Fin n) × Finset (Fin n)
  | [], q => q
  | i :: rest, q =>
      zeroRunState A δ rest (zeroStepState A δ q.1 q.2 i)

























end FbddLow


