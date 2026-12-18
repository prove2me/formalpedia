-- Prove2me | Definitions.hex_64.hex_1c.Def_AsymTradingProphets_Uncrossing
-- name    : AsymTradingProphets_Uncrossing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:56.552172+00:00
-- url     : https://prove2.me/theorems/641ca9e4-53b5-5bd5-a78c-edff28e3e093
-- title:
--   Algorithm 1 (uncrossing) and Algorithm 2 (initial decomposition) on solutions of LPRelax
-- statement:
--   Algorithm 1 repeatedly picks $0\le i<i'<j'<j$ with $x_{i,j},x_{i',j'}>0$, sets $\delta=\min\{x_{i,j},x_{i',j'}\}$, decreases $x_{i,j},x_{i',j'}$ by $\delta$ and increases $x_{i,j'},x_{i',j}$ by $\delta$, until no such crossing pair is left. Algorithm 2 starts at $\ell=1$ and, while $\ell\le T$, adds the interval $[\ell,r]$ where $r\in[\ell,T]$ is the smallest index with $\sum_{i=\ell}^r q^b_i\ge1$ and $\sum_{i=\ell}^r q^s_i\ge1$ ($r=T$ if none), and continues from $r+1$.
--
--   **Formalization Note.** The paper does not prove that Algorithm 1 terminates; an output is any point reached by finitely many iterations at which the loop condition fails (`IsAlg1Output`). Algorithm 2 is computed as a list of intervals $(\ell_d,r_d)$ in order, with at most $T+1$ iterations (each increases $\ell$).
-- source:
--   arXiv:2607.01516v1, Algorithm 1, p. 10; Algorithm 2, p. 11

import Mathlib
import Definitions.hex_29.hex_38.Def_AsymTradingProphets_LPRelax

set_option autoImplicit false

open Classical

namespace AsymTradingProphets

/-! Algorithm 1 (uncrossing, p. 10) and Algorithm 2 (initial decomposition, p. 11) of
arXiv:2607.01516v1. -/

variable {T : ℕ}

/-- One iteration of Algorithm 1 (lines 3-5, p. 10): for some `0 ≤ i < i' < j' < j` with
`x_{i,j} > 0` and `x_{i',j'} > 0`, let `δ = min{x_{i,j}, x_{i',j'}}`, decrease `x_{i,j}` and
`x_{i',j'}` by `δ` and increase `x_{i,j'}` and `x_{i',j}` by `δ`. -/
def UncrossStep (x x' : LPVar T) : Prop :=
  ∃ i i' j' j : Fin (T + 1), i < i' ∧ i' < j' ∧ j' < j ∧ 0 < x i j ∧ 0 < x i' j' ∧
    x' = fun a c =>
      x a c + min (x i j) (x i' j') *
        ((if a = i ∧ c = j' then 1 else 0) + (if a = i' ∧ c = j then 1 else 0) -
          (if a = i ∧ c = j then 1 else 0) - (if a = i' ∧ c = j' then 1 else 0))

/-- The loop condition of Algorithm 1 fails: there is no crossing pair
`0 ≤ i < i' < j' < j` with `x_{i,j} > 0` and `x_{i',j'} > 0`. -/
def NoCrossing (x : LPVar T) : Prop :=
  ¬ ∃ i i' j' j : Fin (T + 1), i < i' ∧ i' < j' ∧ j' < j ∧ 0 < x i j ∧ 0 < x i' j'

/-- `xt` is an output of Algorithm 1 on input `x0`: it is reached from `x0` by finitely many
iterations of the loop body, at a point where the loop condition fails. (The paper does not prove
that the loop terminates; any terminal point of a finite run counts as an output.) -/
def IsAlg1Output (x0 xt : LPVar T) : Prop :=
  Relation.ReflTransGen UncrossStep x0 xt ∧ NoCrossing xt

/-- Line 5 of Algorithm 2 (p. 11): from left end `l`, the smallest `r ∈ [l, T]` with
`Σ_{i=l}^r q^b_i(x) ≥ 1` and `Σ_{i=l}^r q^s_i(x) ≥ 1`, or `r = T` if there is none. -/
noncomputable def alg2Right (x : LPVar T) (l : ℕ) : ℕ :=
  if h : ∃ r, l ≤ r ∧ r ≤ T ∧ 1 ≤ qbSum x l r ∧ 1 ≤ qsSum x l r then Nat.find h else T

/-- The loop of Algorithm 2 run for at most `n` iterations from left end `l`. -/
noncomputable def alg2Aux (x : LPVar T) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, l => if l ≤ T then (l, alg2Right x l) :: alg2Aux x n (alg2Right x l + 1) else []

/-- Algorithm 2 (p. 11): starting from `l = 1` (request `0` is skipped), repeatedly add the
interval `[l, r]` with `r = alg2Right x l` and continue from `r + 1`, while `l ≤ T`. The output is
the list of intervals `(l_d, r_d)` in order. Every iteration increases `l`, so `T + 1`
iterations exhaust the loop. -/
noncomputable def alg2 (x : LPVar T) : List (ℕ × ℕ) :=
  alg2Aux x (T + 1) 1

end AsymTradingProphets


