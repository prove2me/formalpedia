-- Prove2me | Definitions.hex_b4.hex_55.Def_MmsApsXos_Algorithm6
-- name    : MmsApsXos_Algorithm6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:30.378352+00:00
-- url     : https://prove2.me/theorems/b45505af-847a-5223-ae8e-9ce0321439d9
-- title:
--   Algorithm 6: agents U2 in case 4
-- statement:
--   Algorithm 6 (p. 62): from the active set $A_1=U_2$ and the filtrations left by Algorithm 5, at iteration $k$ pick an active $j_k$ with the largest $\hat\beta^k_j=\sum\hat\lambda_j(\hat S_j)v_j(\hat S^k_j)$, build the Lemma A.3 candidate collection from $j_k$'s filtered partition, give $j_k$ an acceptable candidate $B$ maximizing $\frac1{|A_k|-1}\sum_{j\in A_k\setminus\{j_k\}}\hat\beta^k_j(B)$ with $\hat\beta^k_j(B)=\sum\hat\lambda_j(\hat S_j)v_j(\hat S^k_j\setminus B)$, deactivate $j_k$ and remove $B$ from the sets of every remaining active agent.
--
--   **Formalization Note** Ties and sub-bundles are open, so a step is a relation and a run is any sequence obeying it. The objective is the sum, whose maximizers equal the paper's average's since $|A_k|-1=|U_2|-k\ge|W_2|\ge1$ for $k\le n_0$.
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Algorithm 6, pp. 61–62

import Mathlib
import Definitions.hex_b7.hex_af.Def_MmsApsXos_NormalForm

namespace MmsApsXos

/-!
# Algorithm 6 (agents `U2` in case 4)

Feige and Grinberg, *On MMS, APS and XOS*, arXiv:2605.08859v1, Section D.4, pp. 61–62.

At iteration `k` the algorithm picks an active agent `j_k ∈ A_k` with the largest
`β̂^k_j = ∑ λ̂_j(Ŝ_j)·v_j(Ŝ^k_j)`, builds the collection `B^k_{j_k}` from `j_k`'s filtered
partition with Lemma A.3, gives `j_k` an acceptable `B ∈ B^k_{j_k}` maximizing the average
`(1/(|A_k|−1))·∑_{j ∈ A_k \ {j_k}} β̂^k_j(B)`, `β̂^k_j(B) = ∑ λ̂_j(Ŝ_j)·v_j(Ŝ^k_j \ B)`, and
removes `B` from the sets of every agent still active.

**Formalization Note.**
* As for Algorithm 2, ties and the Lemma A.3 sub-bundles are open, so a step is a relation and
  a run (`IsAlg6Run`) is any sequence of states `(As i, Fs i)` (active agents, filtrations; index
  `i` = after `i` iterations) obeying it from `(U2, F0)`, `F0` the filtrations left by
  Algorithm 5.
* The objective is the sum `∑_{j ∈ A_k \ {j_k}} β̂^k_j(B)`; its maximizers are those of the
  paper's average since `|A_k| − 1 = |U2| − k ≥ |W2| ≥ 1` for `k ≤ n0`.
-/

open Finset

/-- `β̂^k_j(B) = ∑_S λ̂_j(S)·v_j(Ŝ^k_j \ B)` (p. 62). -/
noncomputable def betaHatMinus {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (F : Fin n → Finset (Fin m) → Finset (Fin m))
    (j : Fin n) (B : Finset (Fin m)) : ℝ :=
  ∑ S, lam j S * v j (F j S \ B)

/-- One iteration of Algorithm 6 (lines 4–11) from `(A, F)` to `(A', F')` at threshold `a`. -/
def Alg6Step {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (lam : Fin n → Finset (Fin m) → ℝ)
    (a : ℝ) (A : Finset (Fin n)) (F : Fin n → Finset (Fin m) → Finset (Fin m))
    (A' : Finset (Fin n)) (F' : Fin n → Finset (Fin m) → Finset (Fin m)) : Prop :=
  ∃ jk ∈ A, (∀ j ∈ A, remVal (v j) (lam j) (F j) ≤ remVal (v jk) (lam jk) (F jk)) ∧
    ∃ split : Finset (Fin m) → List (Finset (Fin m)),
      IsValidSplit (v jk) a (lam jk) (F jk) split ∧
      ∃ B, IsA3Candidate (v jk) a (lam jk) (F jk) split B ∧ a ≤ v jk B ∧
        (∀ B', IsA3Candidate (v jk) a (lam jk) (F jk) split B' → a ≤ v jk B' →
          ∑ j ∈ A.erase jk, betaHatMinus v lam F j B' ≤ ∑ j ∈ A.erase jk, betaHatMinus v lam F j B) ∧
        A' = A.erase jk ∧ F' = fun j S => if j ∈ A' then F j S \ B else F j S

/-- A run of `k` iterations of Algorithm 6 from the active set `U2` and filtrations `F0`. -/
def IsAlg6Run {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (lam : Fin n → Finset (Fin m) → ℝ)
    (a : ℝ) (U2 : Finset (Fin n)) (F0 : Fin n → Finset (Fin m) → Finset (Fin m)) (k : ℕ)
    (As : ℕ → Finset (Fin n)) (Fs : ℕ → Fin n → Finset (Fin m) → Finset (Fin m)) : Prop :=
  As 0 = U2 ∧ Fs 0 = F0 ∧ ∀ i < k, Alg6Step v lam a (As i) (Fs i) (As (i + 1)) (Fs (i + 1))

end MmsApsXos


