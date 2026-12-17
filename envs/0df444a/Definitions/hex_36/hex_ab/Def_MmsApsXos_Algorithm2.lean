-- Prove2me | Definitions.hex_36.hex_ab.Def_MmsApsXos_Algorithm2
-- name    : MmsApsXos_Algorithm2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:09.87702+00:00
-- url     : https://prove2.me/theorems/36aba65f-1c2f-5d2e-a86c-2e185d8c99dd
-- title:
--   Algorithm 2: efficient greedy allocation for one valuation
-- statement:
--   Algorithm 2 (p. 22) takes one valuation $v$, a normal-form APS-partition $\lambda$ with small items, and the threshold $\alpha$. Starting from $M_1=M$, step $i$ forms the candidate collection $\mathcal B_i$ from the sets $S\cap M_i$ of the support (Lemma A.3 classes and sub-bundles), gives agent $i$ an acceptable $B\in\mathcal B_i$ ($v(B)\ge\alpha$) maximizing
--   $$\beta_{i+1}=\sum_S\lambda_S\,v(S\cap(M_i\setminus B)),$$
--   and sets $M_{i+1}=M_i\setminus B$. $\beta_i=\sum_S\lambda_S v(S\cap M_i)$ is the remaining value.
--
--   **Formalization Note** The paper leaves ties and the Lemma A.3 sub-bundles open, so a step is a relation (some valid sub-bundle choice and some acceptable maximizing candidate) and a run of $k$ steps is any sequence $M_1=\mathrm{univ},\dots$ obeying it; runs are indexed from $0$, so index $i$ holds the paper's $M_{i+1}$. Theorems about Algorithm 2 hold for every run.
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Algorithm 2 and β_i, pp. 21–22

import Mathlib
import Definitions.hex_b7.hex_af.Def_MmsApsXos_NormalForm

namespace MmsApsXos

/-!
# Algorithm 2 (efficient allocation, one valuation) and its remaining value `β_i`

Feige and Grinberg, *On MMS, APS and XOS*, arXiv:2605.08859v1, Section A.1, pp. 21–22.

Input: one valuation `v`, an APS-partition `lam` (normal form of Lemma A.2, small items of
Claim A.1) and the acceptability threshold `α`. With `M_1 = M`, step `i` forms the collection
`B_i` from the support sets `S`: `S ∩ M_i` for class `2α`, the Lemma A.3 sub-bundles of
`S ∩ M_i` for classes `3α` and `1`; it gives agent `i` an acceptable `B ∈ B_i` (`v(B) ≥ α`)
maximizing `β_{i+1} = ∑_S λ_S · v(S ∩ (M_i \ B))`, and sets `M_{i+1} = M_i \ B`.

**Formalization Note.**
* `alg2Beta v lam Mi = ∑_S λ_S · v(S ∩ M_i)` is the paper's `β_i` when `Mi = M_i`.
* The paper leaves the Lemma A.3 sub-bundles and the maximizer's ties open, so a step is a
  relation `Alg2Step v lam α Mi Mnext`: some admissible choice of sub-bundles and some acceptable
  maximizing candidate `B` with `Mnext = Mi \ B`. Theorems about Algorithm 2 hold for every run.
* Runs are indexed from `0`: `IsAlg2Run v lam α k Ms` says `Ms 0 = univ` (the paper's `M_1 = M`)
  and `Ms (i + 1)` follows `Ms i` by a step for every `i < k`; so `Ms i` is the paper's `M_{i+1}`
  and `alg2Beta v lam (Ms i)` the paper's `β_{i+1}`.
-/

open Finset

/-- The remaining value `β_i = ∑_S λ_S · v(S ∩ M_i)` of the APS partition (p. 21). -/
noncomputable def alg2Beta {m : ℕ} (v : Finset (Fin m) → ℝ) (lam : Finset (Fin m) → ℝ)
    (Mi : Finset (Fin m)) : ℝ :=
  ∑ S, lam S * v (S ∩ Mi)

/-- One step of Algorithm 2 (p. 22, lines 3–13) from the remaining items `Mi` to `Mnext`. -/
def Alg2Step {m : ℕ} (v : Finset (Fin m) → ℝ) (lam : Finset (Fin m) → ℝ) (α : ℝ)
    (Mi Mnext : Finset (Fin m)) : Prop :=
  ∃ split : Finset (Fin m) → List (Finset (Fin m)),
    IsValidSplit v α lam (fun S => S ∩ Mi) split ∧
    ∃ B, IsA3Candidate v α lam (fun S => S ∩ Mi) split B ∧ α ≤ v B ∧
      (∀ B', IsA3Candidate v α lam (fun S => S ∩ Mi) split B' → α ≤ v B' →
        alg2Beta v lam (Mi \ B') ≤ alg2Beta v lam (Mi \ B)) ∧
      Mnext = Mi \ B

/-- A run of `k` steps of Algorithm 2 on the items `Fin m`: `Ms 0 = univ` and each `Ms (i+1)`
follows `Ms i` by a step of Algorithm 2. -/
def IsAlg2Run {m : ℕ} (v : Finset (Fin m) → ℝ) (lam : Finset (Fin m) → ℝ) (α : ℝ) (k : ℕ)
    (Ms : ℕ → Finset (Fin m)) : Prop :=
  Ms 0 = Finset.univ ∧ ∀ i < k, Alg2Step v lam α (Ms i) (Ms (i + 1))

end MmsApsXos


