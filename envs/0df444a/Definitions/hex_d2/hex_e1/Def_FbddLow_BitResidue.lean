-- Prove2me | Definitions.hex_d2.hex_e1.Def_FbddLow_BitResidue
-- name    : FbddLow_BitResidue
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T00:50:01.790222+00:00
-- url     : https://prove2.me/theorems/d2e1a6de-2157-59be-af39-54ee37b8f257
-- title:
--   Conditional-subtraction residue primitives
-- statement:
--   For natural numbers $p,x$, define $\operatorname{red}_p(x)=x$ when $x<p$ and $x-p$ otherwise. The module uses this operation to define residue addition, subtraction, and powers of two. Its included supporting lemmas establish the canonical residue bounds under the stated assumptions $p>0$ and appropriately bounded inputs; they do not claim that a single subtraction works for arbitrary $x$.
-- source:
--   Original P10 low-degree sparse-FBDD formalization using the public SparseBDD model https://prove2.me/definitions/84e421ab-4c17-590e-adbe-adf1cfc4211c .

import Definitions.hex_23.hex_31.Def_FbddLow_Proof

@[expose] public section

namespace FbddLow

/-- One conditional-subtraction reduction. On inputs below `2p`, this is
exactly reduction to the canonical residue in `[0,p)`, implemented without
Nat division/modulo. -/
def reduceOnce (p x : ℕ) : ℕ := if x < p then x else x - p

theorem reduceOnce_eq_mod {p x : ℕ} (hp : 0 < p) (hx : x < 2 * p) :
    reduceOnce p x = x % p := by
  unfold reduceOnce
  by_cases h : x < p
  · simp [h, Nat.mod_eq_of_lt h]
  · have hp_le : p ≤ x := by omega
    have hsub : x - p < p := by omega
    rw [if_neg h, Nat.mod_eq_sub_mod hp_le, Nat.mod_eq_of_lt hsub]

theorem reduceOnce_lt {p x : ℕ} (hp : 0 < p) (hx : x < 2 * p) :
    reduceOnce p x < p := by
  rw [reduceOnce_eq_mod hp hx]
  exact Nat.mod_lt _ hp

/-- Canonical natural-number addition modulo p, using at most one subtraction. -/
def addResidue (p a b : ℕ) : ℕ := reduceOnce p (a + b)

/-- Canonical natural-number subtraction modulo p. The numerator is nonnegative
and less than `2p`; reduction is one conditional subtraction. -/
def subResidue (p a b : ℕ) : ℕ := reduceOnce p (a + p - b)

theorem addResidue_lt {p a b : ℕ} (hp : 0 < p) (ha : a < p) (hb : b < p) :
    addResidue p a b < p := by
  unfold addResidue
  apply reduceOnce_lt hp
  omega

theorem subResidue_lt {p a b : ℕ} (hp : 0 < p) (ha : a < p) (hb : b < p) :
    subResidue p a b < p := by
  unfold subResidue
  apply reduceOnce_lt hp
  omega





def powTwoResidue (p : ℕ) : ℕ → ℕ
  | 0 => reduceOnce p 1
  | i + 1 =>
      let half := powTwoResidue p i
      addResidue p half half

theorem powTwoResidue_lt {p i : ℕ} (hp : 0 < p) : powTwoResidue p i < p := by
  induction i with
  | zero =>
      apply reduceOnce_lt hp
      omega
  | succ i ih =>
      exact addResidue_lt hp ih ih
























end FbddLow


