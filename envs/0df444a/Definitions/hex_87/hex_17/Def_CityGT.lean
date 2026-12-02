-- Prove2me | Definitions.hex_87.hex_17.Def_CityGT
-- name    : CityGT
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-01T12:15:35.32098+00:00
-- url     : https://prove2.me/theorems/87177d36-354d-5f47-b4d6-ea5e003f5556
-- title:
--   Inverting a random permutation with advice
-- statement:
--   Let $X$ be a finite set. An **oracle computation** with outputs in $\alpha$ is an adaptive query tree: at each node it either returns a value, or queries a point $x\in X$ and continues depending on the oracle's answer. Given an oracle $O:X\to X$, its **output** and its **list of queries** are obtained by following the tree. It **makes at most $q$ queries** if for every oracle $O$ the list of queries has length at most $q$.
--
--   An **inverter with $a$ bits of advice** is a map $A$ that assigns to each advice string $s\in[2^a]$ and target $y\in X$ an oracle computation $A(s,y)$ with outputs in $X$. For a permutation $\pi$ of $X$, the set of **inverted points** is
--   $$\mathrm{Inv}_A(s,\pi)=\{\,y\in X : A(s,y)^\pi=\pi^{-1}(y)\,\},$$
--   where $A(s,y)^\pi$ is the output with oracle $\pi$. Probabilities over permutations are uniform over all $|X|!$ permutations.
-- source:
--   R. Gennaro, L. Trevisan, Lower Bounds on the Efficiency of Generic Cryptographic Constructions, FOCS 2000, https://eprint.iacr.org/2000/017 (random permutations are one-way against non-uniform oracle circuits of size 2^{n/5}, by compression); journal version with Y. Gertner, J. Katz, SIAM J. Comput. 35(1), 2005, https://doi.org/10.1137/S0097539704443276.

import Mathlib

/-!
# Inverting a random permutation with advice (Gennaro–Trevisan)

A random permutation `π` of a finite set `X` is attacked by a non-uniform inverter: an
`a`-bit advice string `adv π` that may depend arbitrarily on the whole permutation, followed
by a deterministic adaptive algorithm that, on input `y`, makes at most `q` queries to `π`
and outputs a guess for `π⁻¹ y`.
-/

namespace CityGT

/-- A deterministic algorithm with oracle access to a function `X → X`, as an adaptive
query tree. -/
inductive OComp (X α : Type) where
  | ret : α → OComp X α
  | query : X → (X → OComp X α) → OComp X α

namespace OComp

variable {X α : Type}

/-- The output of `c` with oracle `O`. -/
def eval (O : X → X) : OComp X α → α
  | ret a => a
  | query x k => eval O (k (O x))

/-- The queries made by `c` with oracle `O`, in order. -/
def queries (O : X → X) : OComp X α → List X
  | ret _ => []
  | query x k => x :: queries O (k (O x))

/-- `c` makes at most `q` queries, whatever the oracle. -/
def QueryBounded (c : OComp X α) (q : ℕ) : Prop :=
  ∀ O : X → X, (c.queries O).length ≤ q

end OComp

/-- An inverter with `a` bits of advice: on advice `s` and input `y`, it runs the query
tree `A s y` and outputs its result as a guess for the preimage of `y`. -/
abbrev Inverter (X : Type) (a : ℕ) := Fin (2 ^ a) → X → OComp X X

/-- The set of points `y` that `A` inverts on permutation `π` with advice `s`. -/
def inverted {X : Type} [Fintype X] [DecidableEq X] {a : ℕ} (A : Inverter X a) (s : Fin (2 ^ a))
    (π : Equiv.Perm X) : Finset X :=
  Finset.univ.filter fun y => (A s y).eval π = π.symm y

/-- Probability of an event over a uniformly random permutation of `X`. -/
noncomputable def probPerm {X : Type} [Fintype X] [DecidableEq X] (E : Equiv.Perm X → Prop) :
    ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card (Equiv.Perm X) : ℝ)

end CityGT


