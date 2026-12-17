-- Prove2me | Definitions.hex_1f.hex_a5.Def_InterdepComplexity_Truthfulness
-- name    : InterdepComplexity_Truthfulness
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:05:10.879816+00:00
-- url     : https://prove2.me/theorems/1fa5c5b1-5767-5b7c-a6e6-b392f405467b
-- title:
--   Payments, utilities, (IC), (IR) and truthful implementability
-- statement:
--   A payment rule is $p_i:[k]^n\to\mathbb R_{\ge0}$. Utilities (p. 5): good $u_i(b;s)=x_i(b)v_i(s)-p_i(b)$; chore $u_i(b;s)=p_i(b)-x_i(b)c_i(s)$. (IC): $u_i(s_i,s_{-i};s)\ge u_i(b_i,s_{-i};s)$ for all $s,i,b_i$; (IR): $u_i(s;s)\ge0$. An allocation rule $x$ **can be implemented truthfully** if some payment rule with $p\ge0$ satisfies (IC) and (IR) (`ImplementableGood v x`, `ImplementableChore c x`). For randomized $x$ these are expected utilities.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 2.1, p. 5

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-!
# Payments, utilities and truthful implementation

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1,
Section 2.1 (p. 5, PDF 6): payments `p_i : [k]^n → ℝ_{≥0}`, quasi-linear utilities, (IC), (IR).

**Formalization Note.**
* A payment rule is a real table `p : Fin n → Profile n k → ℝ` with `p i b ≥ 0` (the paper's
  codomain `ℝ_{≥0}`), charged to agent `i` (good) or paid to agent `i` (chore) at the bid
  profile `b`.
* Utilities: good `u_i(b; s) = x_i(b)·v_i(s) − p_i(b)`, chore `u_i(b; s) = p_i(b) − x_i(b)·c_i(s)`.
  For a randomized rule this is the expected utility (truthfulness in expectation, p. 6).
* (IC): for all `s`, `i`, `b_i`: `u_i(s_i, s_{-i}; s) ≥ u_i(b_i, s_{-i}; s)`; the bid profile
  `(b_i, s_{-i})` is `Function.update s i b_i`. (IR): `u_i(s; s) ≥ 0`.
* "`x` can be implemented truthfully" means some payment rule satisfies (IC) and (IR).
-/

/-- Utility of agent `i` for a good (p. 5): `u_i(b; s) = x_i(b)·v_i(s) − p_i(b)`. -/
def utilGood {n k : ℕ} (v : Fin n → Profile n k → ℝ) (x p : Fin n → Profile n k → ℝ)
    (i : Fin n) (b s : Profile n k) : ℝ :=
  x i b * v i s - p i b

/-- Utility of agent `i` for a chore (p. 5): `u_i(b; s) = p_i(b) − x_i(b)·c_i(s)`. -/
def utilChore {n k : ℕ} (c : Fin n → Profile n k → ℝ) (x p : Fin n → Profile n k → ℝ)
    (i : Fin n) (b s : Profile n k) : ℝ :=
  p i b - x i b * c i s

/-- A mechanism `(x, p)` for a good is truthful: `p ≥ 0`, (IC) and (IR) (p. 5). -/
def IsTruthfulGood {n k : ℕ} (v : Fin n → Profile n k → ℝ) (x p : Fin n → Profile n k → ℝ) :
    Prop :=
  (∀ i b, 0 ≤ p i b) ∧
  (∀ (s : Profile n k) (i : Fin n) (bi : Fin k),
      utilGood v x p i (Function.update s i bi) s ≤ utilGood v x p i s s) ∧
  (∀ (s : Profile n k) (i : Fin n), 0 ≤ utilGood v x p i s s)

/-- A mechanism `(x, p)` for a chore is truthful: `p ≥ 0`, (IC) and (IR) (p. 5). -/
def IsTruthfulChore {n k : ℕ} (c : Fin n → Profile n k → ℝ) (x p : Fin n → Profile n k → ℝ) :
    Prop :=
  (∀ i b, 0 ≤ p i b) ∧
  (∀ (s : Profile n k) (i : Fin n) (bi : Fin k),
      utilChore c x p i (Function.update s i bi) s ≤ utilChore c x p i s s) ∧
  (∀ (s : Profile n k) (i : Fin n), 0 ≤ utilChore c x p i s s)

/-- The allocation rule `x` can be implemented truthfully when allocating a good. -/
def ImplementableGood {n k : ℕ} (v : Fin n → Profile n k → ℝ) (x : AllocRule n k) : Prop :=
  ∃ p : Fin n → Profile n k → ℝ, IsTruthfulGood v x p

/-- The allocation rule `x` can be implemented truthfully when allocating a chore. -/
def ImplementableChore {n k : ℕ} (c : Fin n → Profile n k → ℝ) (x : AllocRule n k) : Prop :=
  ∃ p : Fin n → Profile n k → ℝ, IsTruthfulChore c x p

end InterdepComplexity


