-- Prove2me | Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX
-- name    : IdentifyControl_SetCoverX
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:56:05.636564+00:00
-- url     : https://prove2.me/theorems/beb90343-4fc7-57f3-b59c-2d0cae2b2cd7
-- title:
--   The set $X$ built from a set cover instance (proof of Theorem 6.2)
-- statement:
--   This file defines the vector set $X$ that the proof of Theorem 6.2 builds from a set cover instance.
--
--   Let $U=\{0,\dots,n-1\}$ and let $T_0,\dots,T_{r-1}\subseteq U$ be the sets of the instance. Put $k=\lceil\log_2 n\rceil$ and $\ell=2^k$. The ground set of arcs is
--   $$E=\{e_{T,i} : T\in\{T_0,\dots,T_{r-1}\},\ i<\ell\}\ \cup\ \{e'_j : j<k\}.$$
--
--   1. For $h<\ell$, the vector $\bar x^h\in\{0,1\}^E$ is $0$ on every $e_{T,i}$ and carries the binary representation of $h$ on $e'_0,\dots,e'_{k-1}$, so that $\bar x^h_{e'_j}$ is bit $j$ of $h$.
--   2. For $u\in U$ and $i<\ell$, the vector $x^{u,i}$ has $x^{u,i}_{e_{T,i}}=1$ iff $u\in T$, is $0$ on $e_{T,i'}$ for $i'\neq i$, and carries the binary representation of $u$ on the arcs $e'_j$.
--   3. $X=\{x^{u,i}: u\in U,\ i<\ell\}\cup\{\bar x^h : h<\ell\}$.
--
--   The reduction encodes set cover into minimum identifying sets: by Claim 6.3, identifying sets for $X$ are exactly the sets that contain every $e'_j$ and, for each $i<\ell$, a set cover in the $i$-th copy.
--
--   **Formalization Note** $e_{T,i}$ is `Sum.inl (T, i)` and $e'_j$ is `Sum.inr j`; $k$ is `Nat.clog 2 n`; vectors are real-valued functions on the arc type.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 18 (PDF 19): definitions of E, x-bar^h, x^{u,i} and X

import Mathlib

set_option autoImplicit false

/-! # The set `X` built from a set cover instance (proof of Theorem 6.2)

Klimm and Matuschke, arXiv:2602.16311v1, proof of Theorem 6.2, p. 18 (PDF 19). A set cover
instance has ground set `U = {0, …, n − 1}` and sets `T_0, …, T_{r−1}`; `k = ⌈log₂ n⌉`, `ℓ = 2^k`.
The arcs are `e_{T,i}` (`T` a set, `i < ℓ`) and `e'_j` (`j < k`). -/

namespace IdentifyControl.SCX

/-- `k = ⌈log₂ n⌉` -/
def kk (n : ℕ) : ℕ := Nat.clog 2 n

/-- `ℓ = 2^k` -/
def ll (n : ℕ) : ℕ := 2 ^ kk n

/-- the arcs: `e_{T,i}` is `Sum.inl (T, i)` and `e'_j` is `Sum.inr j` -/
abbrev Arc (n r : ℕ) : Type := (Fin r × Fin (ll n)) ⊕ Fin (kk n)

/-- `x̄^h`: zero on every `e_{T,i}`, the binary code of `h` on `e'_0, …, e'_{k−1}` -/
def xbar (n r h : ℕ) : Arc n r → ℝ
  | Sum.inl _ => 0
  | Sum.inr j => if h.testBit j.val then 1 else 0

/-- `x^{u,i}`: the indicator of `u ∈ T` on `e_{T,i}`, zero on `e_{T,i'}` for `i' ≠ i`, and the
binary code of `u` on `e'_0, …, e'_{k−1}` -/
def xui {n r : ℕ} (fam : Fin r → Finset (Fin n)) (u : Fin n) (i : Fin (ll n)) : Arc n r → ℝ
  | Sum.inl (T, i') => if i' = i ∧ u ∈ fam T then 1 else 0
  | Sum.inr j => if u.val.testBit j.val then 1 else 0

/-- `X = {x^{u,i} : u ∈ U, i < ℓ} ∪ {x̄^h : h < ℓ}` -/
def Xsc {n r : ℕ} (fam : Fin r → Finset (Fin n)) : Set (Arc n r → ℝ) :=
  {x | (∃ (u : Fin n) (i : Fin (ll n)), x = xui fam u i) ∨ ∃ h < ll n, x = xbar n r h}

end IdentifyControl.SCX


