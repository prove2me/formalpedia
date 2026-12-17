-- Prove2me | Definitions.hex_98.hex_6a.Def_MaynardLocalCore
-- name    : MaynardLocalCore
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:02:17.416269+00:00
-- url     : https://prove2.me/theorems/986a2cd9-21ee-525b-91e9-aadb49187f14
-- title:
--   Compressed local factors for Maynard’s primed divisor sums
-- statement:
--   These declarations give the compressed finite configurations of Maynard’s local divisor sums. A configuration is either empty or one active coordinate block, of the form left, right, or paired. The decoded natural divisors are $1$ or $p$, while the denominator is the LCM of all four divisor families.
--
--   The predicates retain Möbius factors, complex divisor powers, pairwise coprimality of coordinate blocks, and the exact ordered cross condition
--
--   $$\gcd(e_i e_i',d_j d_j')\mid\bigl(mq(h_j-h_i)-1,P_y\bigr).$$
--
--   The differences $h_j-h_i$ are formed in the integers, and the possible gcd $p^2$ is retained. Separate frequency normalizations $\log x$ and $\log y$ are provided. These are definitions of the finite combinatorial interface, not statements of convergence or asymptotic estimates.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, the primed local sum preceding (6.8), pp. 8–9; TeX declarations of block coprimality, ordered cross-divisibility, LCM denominator, and logarithmic scales.

import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace MaynardLocal

inductive PairKind where
  | left
  | right
  | both
  deriving DecidableEq

instance : Fintype PairKind where
  elems := {PairKind.left, PairKind.right, PairKind.both}
  complete := by intro x; cases x <;> simp

/-- Exact compressed form of the within-family pairwise coprimality condition
in Maynard's primed sum: empty, or one of three blocks at one coordinate. -/
abbrev Family (k : ℕ) := Option (Fin k × PairKind)

def PairKind.hasLeft : PairKind → Bool
  | left | both => true
  | right => false

def PairKind.hasRight : PairKind → Bool
  | right | both => true
  | left => false

/-- Decode a compressed family to one of its two natural divisor sequences. -/
def divisor (p : ℕ) {k : ℕ} (f : Family k) (take : PairKind → Bool) (i : Fin k) : ℕ :=
  match f with
  | none => 1
  | some (j, t) => if i = j ∧ take t then p else 1

/-- The LCM `[d,d',e,e']`; taking the LCM of the four products is the same
as taking the LCM of all their factors. -/
def denominator (p : ℕ) {k : ℕ} (d e : Family k) : ℕ :=
  Nat.lcm
    (Nat.lcm (∏ i, divisor p d PairKind.hasLeft i)
      (∏ i, divisor p d PairKind.hasRight i))
    (Nat.lcm (∏ i, divisor p e PairKind.hasLeft i)
      (∏ i, divisor p e PairKind.hasRight i))


/-- The literal local summand in Maynard (6.7)-(6.8), restricted to
`[d,d',e,e'] ∣ p` and reindexed by the within-family coprimality conditions. -/
noncomputable def sourceTerm (p : ℕ) {k : ℕ} (s s' r r' : Fin k → ℂ) (d e : Family k) : ℂ :=
  ((∏ i, ((ArithmeticFunction.moebius (divisor p d PairKind.hasLeft i) : ℤ) : ℂ)) *
    (∏ i, ((ArithmeticFunction.moebius (divisor p d PairKind.hasRight i) : ℤ) : ℂ)) *
    (∏ i, ((ArithmeticFunction.moebius (divisor p e PairKind.hasLeft i) : ℤ) : ℂ)) *
    (∏ i, ((ArithmeticFunction.moebius (divisor p e PairKind.hasRight i) : ℤ) : ℂ)) *
    (∏ i, ((divisor p d PairKind.hasLeft i : ℕ) : ℂ) ^ (-s i)) *
    (∏ i, ((divisor p d PairKind.hasRight i : ℕ) : ℂ) ^ (-s' i)) *
    (∏ i, ((divisor p e PairKind.hasLeft i : ℕ) : ℂ) ^ (-r i)) *
    (∏ i, ((divisor p e PairKind.hasRight i : ℕ) : ℂ) ^ (-r' i))) /
    (denominator p d e : ℂ)

/-- The shifted-prime determinant entry, with the `e_i,d_j` orientation. -/
def shift (m q : ℕ) {k : ℕ} (h : Fin k → ℤ) (i j : Fin k) : ℤ :=
  (m : ℤ) * (q : ℤ) * (h j - h i) - 1

/-- Maynard's `Δ_{m,q}`. -/
def Delta (m q : ℕ) {k : ℕ} (h : Fin k → ℤ) : ℤ :=
  ∏ i, ∏ j, shift m q h i j

/-- The product whose pairwise coprimality is imposed in the primed sum. -/
def blockProduct (p : ℕ) {k : ℕ} (f : Family k) (i : Fin k) : ℕ :=
  divisor p f PairKind.hasLeft i * divisor p f PairKind.hasRight i

/-- Literal shifted-prime cross condition `(e_i e'_i, d_j d'_j) ∣
(mq(h_j-h_i)-1,P_y)`. In particular, the gcd can be `p^2` in the `both/both`
case; this definition does not weaken it to divisibility by `p`. -/
def actualCrossAllowed (p Py m q : ℕ) {k : ℕ} (h : Fin k → ℤ)
    (d e : Family k) (i j : Fin k) : Prop :=
  let g := Nat.gcd (blockProduct p e i) (blockProduct p d j)
  (g : ℤ) ∣ shift m q h i j ∧ g ∣ Py

/-- A useful prime-level consequence of the literal cross condition. -/
def crossAllowed (p Py m q : ℕ) {k : ℕ} (h : Fin k → ℤ) (i j : Fin k) : Prop :=
  (p : ℤ) ∣ shift m q h i j ∧ p ∣ Py

/-- The primed condition, including coprimality with `P_w` and the
shifted-prime cross restriction. Within-family pairwise coprimality is already
encoded by `Family`. -/
def admissible (p Pw Py m q : ℕ) {k : ℕ} (h : Fin k → ℤ)
    (d e : Family k) : Prop :=
  ((d.isSome ∨ e.isSome) → ¬ p ∣ Pw) ∧
    match d, e with
    | some (j, _), some (i, _) => actualCrossAllowed p Py m q h d e i j
    | _, _ => True


/-- The literal local primed sum `K_p` in the compressed coordinates. -/
noncomputable def localSum (p Pw Py m q : ℕ) {k : ℕ} (h : Fin k → ℤ)
    (s s' r r' : Fin k → ℂ) : ℂ := by
  classical
  exact ∑ d : Family k, ∑ e : Family k,
    if admissible p Pw Py m q h d e then sourceTerm p s s' r r' d e else 0


/-- Complex frequencies normalized at an arbitrary real logarithmic scale. -/
noncomputable def frequency (L : ℝ) {k : ℕ} (ξ : Fin k → ℝ) (i : Fin k) : ℂ :=
  (1 + Complex.I * (ξ i : ℂ)) / (L : ℂ)


end MaynardLocal


