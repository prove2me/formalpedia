-- Prove2me | Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
-- name    : FrictionAuction_Algorithm1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:36.092615+00:00
-- url     : https://prove2.me/theorems/fb2f141c-869f-5717-9a4a-f7687a64c4bf
-- title:
--   Local Stability Condition and runs of Algorithm 1
-- statement:
--   1. **(LSC)** (p. 8): $d\in\mathbb R^M_+$ satisfies (LSC) at $p$ if there is $\delta>0$ such that for every $\varepsilon\in[0,\delta)$, $\operatorname{supp}^+(d)$ is the minimal maximizer of $O(\cdot;p+\varepsilon d)$.
--   2. **One iteration** of Algorithm 1 from $p$ along $d$: $d$ satisfies (LSC) at $p$, $X^*=\operatorname{supp}^+(d)\ne\emptyset$, and the new price is $p+\bar c\,d$, where the step size $\bar c$ is the least upper bound of $\{\lambda\ge0: X^*\text{ is the minimal maximizer of }O(\cdot;p+\lambda'd)\ \forall\lambda'\in[0,\lambda)\}$ — the first occurrence of event (a) ($X^*$ ceases to be the minimal maximizer) or (b) ((LSC) fails while $X^*$ remains). A real least upper bound must exist.
--   3. A **partial run** with $T$ iterations: $P_0=0$ and iteration $t$ goes from $P_t$ along $D_t$ to $P_{t+1}$ for $t<T$; a **run** also stops at Line 3: $X^*(P_T)=\emptyset$, output $p^*=P_T$.
--   4. Iteration $t$ **ends with event (a)** if $\operatorname{supp}^+(D_t)$ is no longer the minimal maximizer at $P_{t+1}$, otherwise with event (b).
--
--   **Formalization Note** The step size is stated with `IsLUB` (never a real `sSup`, whose value on an unbounded set is $0$); an unbounded set of admissible steps is not an iteration.
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Algorithm 1 and (LSC), p. 8

import Mathlib
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market

namespace FrictionAuction

/-!
# The Local Stability Condition and runs of Algorithm 1

Oki and Sato, arXiv:2604.10563v3: (LSC) and Algorithm 1 (p. 8).

**Formalization Note.**
* `LSC mk p d`: `d ∈ ℝ^M_+` and there is `δ > 0` such that for every `ε ∈ [0, δ)` the set
  `supp⁺(d)` is the unique minimal maximizer of `O(·; p + εd)` (p. 8). At `ε = 0` this gives
  `supp⁺(d) = X*(p)`.
* One iteration of Line 4 from price `p` along `d` (Line 2 having chosen `d` with (LSC) and
  `X* = supp⁺(d) ≠ ∅`) moves to `p + c̄ d`, where the step size `c̄(p, d)` is the first point at
  which event (a) or (b) occurs: the least upper bound of
  `{λ ≥ 0 : X* is the minimal maximizer of O(·; p + λ' d) for all λ' ∈ [0, λ)}`. If `X*` stops
  being the minimal maximizer at `p + λd` (event (a)) the set is `[0, λ]`; if `X*` is still the
  minimal maximizer at `p + λd` but (LSC) fails there (event (b)), `X*` fails at points
  arbitrarily close after `λ`. The step is stated with `IsLUB` and a real `c̄`, so an iteration
  whose set is unbounded (no stopping event) is not an iteration: a run needs every step finite.
  By (LSC) the set contains `[0, δ]`, so `c̄ ≥ δ > 0`.
* `IsPartialRun mk T P D`: `P 0 = 0` and the first `T` iterations are done with prices
  `P 0, …, P T` and directions `D 0, …, D (T−1)`. `IsRun` adds Line 3's stop: `X*(P T) = ∅`.
* An iteration `t` ends with event (a) when `supp⁺(D t)` is no longer the minimal maximizer at
  `P (t+1)`; otherwise it ends with event (b).
-/

open Finset

variable {N M : Type} [Fintype N] [Fintype M] [DecidableEq M]

/-- Local Stability Condition (LSC) (p. 8). -/
def LSC (mk : Market N M) (p d : M → ℝ) : Prop :=
  (∀ j, 0 ≤ d j) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ ε : ℝ, 0 ≤ ε → ε < δ → IsMinMaxOverDemanded mk (p + ε • d) (posSupp d)

/-- The set whose least upper bound is the step size `c̄(p, d)` of Line 4 (p. 8). -/
def stepSet (mk : Market N M) (p d : M → ℝ) : Set ℝ :=
  {lam | 0 ≤ lam ∧ ∀ lam' : ℝ, 0 ≤ lam' → lam' < lam →
    IsMinMaxOverDemanded mk (p + lam' • d) (posSupp d)}

/-- One iteration of Algorithm 1 (Lines 2 and 4, p. 8) from `p` along `d`, ending at `p'`. -/
def IsIteration (mk : Market N M) (p d p' : M → ℝ) : Prop :=
  LSC mk p d ∧ (posSupp d).Nonempty ∧
    ∃ c : ℝ, IsLUB (stepSet mk p d) c ∧ p' = p + c • d

/-- The first `T` iterations of Algorithm 1 from `p = 0` (Line 1). -/
def IsPartialRun (mk : Market N M) (T : ℕ) (P D : ℕ → M → ℝ) : Prop :=
  P 0 = 0 ∧ ∀ t < T, IsIteration mk (P t) (D t) (P (t + 1))

/-- A complete run of Algorithm 1 with `T` iterations, stopping at Line 3 (`X*(P T) = ∅`) with
output `p* = P T`. -/
def IsRun (mk : Market N M) (T : ℕ) (P D : ℕ → M → ℝ) : Prop :=
  IsPartialRun mk T P D ∧ IsMinMaxOverDemanded mk (P T) ∅

/-- Iteration `t` ends with event (a): `X* = supp⁺(D t)` is no longer the minimal maximizer of
`O(·; P (t+1))`. -/
def EndsWithEventA (mk : Market N M) (P D : ℕ → M → ℝ) (t : ℕ) : Prop :=
  ¬ IsMinMaxOverDemanded mk (P (t + 1)) (posSupp (D t))

end FrictionAuction


