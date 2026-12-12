-- Prove2me | Definitions.hex_a5.hex_0c.Def_SmoothVDCP_Computation
-- name    : SmoothVDCP_Computation
-- status  : Definition
-- author  : @agupte
-- created : 2026-12-12T06:43:49.711909+00:00
-- url     : https://prove2.me/theorems/a50cc271-99d8-54b1-9453-da84f35f517c
-- title:
--   Bit strings and polynomial-time computability
-- statement:
--   This file fixes the classical-computation conventions used by the mission.
--
--   A function $f$ from bit strings to bit strings is **polynomial-time computable**, written $\mathrm{PolyTimeBits}(f)$, if there is a deterministic Turing machine — in Mathlib's bundled multi-stack model (`Turing.FinTM2`, `Turing.TM2ComputableInPolyTime`) — and a polynomial $P$ such that on every input $w$ the machine halts within $P(|w|)$ steps with output $f(w)$. Bit strings are encoded as themselves.
--
--   Natural numbers are written with two self-delimiting codes:
--   1. the **unary code** of $k$: $k$ ones followed by a zero;
--   2. the **binary code** of $k$: the little-endian binary digits of $k$, each preceded by a flag bit $1$, followed by a terminating $0$.
--
--   For the degree-$d$ relation problem of Theorem 3.4, an instance $(p,n,d,\mathbf a_1,\dots,\mathbf a_\ell)$ with $\mathbf a_i\in\mathbb F_p^n$ is encoded as $p,n,d,\ell$ in unary followed by the entries of $\mathbf a_1,\dots,\mathbf a_\ell$ (as integers in $\{0,\dots,p-1\}$) in binary; an output vector $\mathbf u\in\mathbb F_p^\ell$ is encoded by its entries in binary. Because $p$ and $\ell$ appear in unary, time polynomial in the input length is the same as time $\mathrm{poly}(\ell,p)$.
--
--   **Formalization Note** These conventions make "a deterministic algorithm running in time $T$" a concrete statement about Mathlib's Turing machines; any reasonable alternative encoding changes running times only polynomially.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §3.1 (Theorem 3.4: deterministic algorithm running in time poly(ℓ, p)) and §4.5 (Algorithm 4.15, Corollary 4.18: running time)

import Mathlib

/-!
# Bit strings and polynomial-time computability

Shared classical-computation conventions for the formalization of
A. Gupte, *A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with
Smooth Modulus*, arXiv:2611.18857v1 (2026).

* `PolyTimeBits f`: the function `f` on bit strings is computed by a deterministic Turing
  machine in time polynomial in the length of its input, in Mathlib's bundled multi-stack
  Turing machine model `Turing.TM2ComputableInPolyTime`, with bit strings encoded as
  themselves.
* `unaryBits`, `natBits`: self-delimiting unary and binary codes of natural numbers.
-/

namespace SmoothVDCP

/-- A function on bit strings is computable in polynomial time: some deterministic bundled TM2
Turing machine (Mathlib's `Turing.FinTM2`) maps every input `w` to `f w` within `P(|w|)` steps,
for a fixed polynomial `P`. Bit strings are encoded as themselves (input and output alphabets
`Bool`). -/
def PolyTimeBits (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) f)

/-- Self-delimiting unary code of `k`: `k` ones followed by one zero. -/
def unaryBits (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-- Self-delimiting binary code of `k`: the little-endian binary digits of `k`
(`Nat.bits k`, empty for `k = 0`), each preceded by a `true` flag, then a terminating
`false`. Its length is `2 * (number of binary digits of k) + 1`. -/
def natBits (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false]

/-- Input encoding for the degree-`d` relation problem of Theorem 3.4: the prime `p`, the
dimension `n`, the degree `d` and the number of vectors `ℓ` in unary, followed by the entries
`(a i k).val` of the vectors `a 0, …, a (ℓ-1) ∈ 𝔽_p^n` in self-delimiting binary, vector by
vector. Writing `p` in unary makes "polynomial in the input length" the same as "polynomial
in `ℓ` and `p`" (the source's `poly(ℓ, p)`). -/
def relationInputBits (p n d ℓ : ℕ) (a : Fin ℓ → Fin n → ZMod p) : List Bool :=
  unaryBits p ++ unaryBits n ++ unaryBits d ++ unaryBits ℓ ++
    (List.finRange ℓ).flatMap (fun i => (List.finRange n).flatMap (fun k => natBits (a i k).val))

/-- Output encoding of a vector `u ∈ 𝔽_p^ℓ`: its entries `(u i).val` in self-delimiting
binary. -/
def vectorBits {p ℓ : ℕ} (u : Fin ℓ → ZMod p) : List Bool :=
  (List.finRange ℓ).flatMap (fun i => natBits (u i).val)

end SmoothVDCP


