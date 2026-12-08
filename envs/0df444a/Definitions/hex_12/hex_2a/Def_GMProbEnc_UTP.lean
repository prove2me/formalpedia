-- Prove2me | Definitions.hex_12.hex_2a.Def_GMProbEnc_UTP
-- name    : GMProbEnc_UTP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:44.230727+00:00
-- url     : https://prove2.me/theorems/122a8a5d-9159-599e-afdd-3ecb922a35de
-- title:
--   Unapproximable trapdoor predicates (UTP)
-- statement:
--   **Definition (Section 3, pp. 277–278).** Let $N'$ be an infinite subset of $\mathbb N$; for $k\in N'$ let $S_k$ be a set of $k$-bit strings and, for $i\in S_k$, $\Omega_i$ a set of integers with at most $k$ bits and $B_i:\Omega_i\to\{0,1\}$. Set $\Omega_i^v=\{x\in\Omega_i: B_i(x)=v\}$. $\mathbf B=\bigcup_{k\in N'}\{B_i\mid i\in S_k\}$ is an **unapproximable trapdoor predicate** if:
--
--   1. (**unapproximable**) for all polynomials $P_1,P_2$, the size $c_k$ of a minimum circuit $C[\cdot,\cdot]$ such that $C[\cdot,i]$ $(1/P_1(k))$-approximates $B_i$ for at least a fraction $1/P_2(k)$ of the $i\in S_k$ grows faster than any polynomial in $k$ ($k\in N'$);
--   2. (**trapdoor**) there is a secret function $\sigma$ such that
--      - (a) a probabilistic machine $T_1$ running in expected polynomial time selects, on input $(i,v)$, each $x\in\Omega_i^v$ with probability $1/|\Omega_i^v|$;
--      - (b) $|\sigma(i)|<Q(|i|)$ for a polynomial $Q$, and a polynomial-time machine $T_2$ has $T_2[i,\sigma(i),x]=B_i(x)$ for all $i\in S_k$, $x\in\Omega_i$;
--      - (c) (*constructibility*) a probabilistic machine running in expected polynomial time in $k$ selects, for every $k\in N'$, each pair $(i,\sigma(i))$, $i\in S_k$, with probability $1/|S_k|$.
--
--   `IsUTPWith F σ` fixes the secret function; `IsUTP F` says some $\sigma$ works. The circuit $C[x,i]$ receives the $k$ bits of $x$ followed by the index $i$.
--
--   **Formalization Note** Indices and secrets are bit strings. "Probabilistic polynomial time" for the exact samplers (a), (c) is Las Vegas expected polynomial time (see `GMProbEnc.Basic`); a worst-case bound would make exact uniform sampling impossible whenever $|\Omega_i^v|$ or $|S_k|$ is not a power of 2.
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Section 3, pp. 277–278 (definition of a UTP)

import Mathlib
import Definitions.hex_31.hex_05.Def_GMProbEnc_Basic

set_option autoImplicit false

open Polynomial

noncomputable section

namespace GMProbEnc

/-! # Unapproximable trapdoor predicates (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984),
Section 3, pp. 277–278) -/

open PPADSIS.SubexpSIS

/-- A **collection of predicates** `B = ⋃_{k ∈ N'} {B_i : Ω_i → {0,1} | i ∈ S_k}` (p. 277): an index
set `N' ⊆ ℕ`, for each `k` a finite set `S_k` of `k`-bit strings, for each index `i` a finite set
`Ω_i` of integers and the predicate `B_i` on it. The paper's requirements on this data (`N'`
infinite, `S_k` consists of `k`-bit strings, `Ω_i` of integers with at most `k` bits) are
`PredFamily.WF`. -/
structure PredFamily where
  idx : Set ℕ
  S : ℕ → Finset (List Bool)
  Ω : List Bool → Finset ℕ
  B : List Bool → ℕ → Bool

/-- The data of p. 277: `N'` is infinite, every `i ∈ S_k` is a `k`-bit string, every `x ∈ Ω_i`
(`i ∈ S_k`) has at most `k` bits. -/
def PredFamily.WF (F : PredFamily) : Prop :=
  F.idx.Infinite ∧ (∀ k ∈ F.idx, ∀ i ∈ F.S k, i.length = k) ∧
    (∀ k ∈ F.idx, ∀ i ∈ F.S k, ∀ x ∈ F.Ω i, x < 2 ^ k)

/-- `Ω_i^v = {x ∈ Ω_i | B_i(x) = v}` (p. 277, clause (2)). -/
def PredFamily.Ωv (F : PredFamily) (i : List Bool) (v : Bool) : Finset ℕ :=
  (F.Ω i).filter fun x => F.B i x = v

/-- The input of a circuit `C[x, i]` (p. 277, clause (1)): the `k` bits of `x` (big-endian, the
published `bitsBE`), followed by the `k`-bit index `i`. -/
def utpInput (k x : ℕ) (i : List Bool) : List Bool := bitsBE k x ++ i

/-- **Clause (1), `B` is unapproximable** (p. 277): for all polynomials `P₁, P₂`, the size `c_k` of
a minimum circuit `C[·,·]` such that `C[·, i]` `(1/P₁(k))`-approximates `B_i` for at least a
fraction `1/P₂(k)` of the `i ∈ S_k` grows faster than any polynomial in `k` (`k ∈ N'`): for every
polynomial `R`, for all sufficiently large `k ∈ N'`, every such circuit has more than `R(k)` gates. -/
def PredFamily.IsUnapproximable (F : PredFamily) : Prop :=
  ∀ P₁ P₂ : ℕ[X], PosPoly P₁ → PosPoly P₂ → ∀ R : ℕ[X],
    EventuallyIn F.idx fun k => ∀ C : Circuit (k + k) 1,
      AtLeastFraction (F.S k)
          (fun i => Approximates (F.Ω i) (F.B i) (fun x => C.bit (utpInput k x i)) (recip P₁ k))
          (recip P₂ k) →
        R.eval k < C.size

/-- **Clause (2), `B` is trapdoor, with secret `σ`** (pp. 277–278).
* (b) `|σ(i)| < Q(|i|)` for a polynomial `Q`, and a polynomial-time machine `T₂` (the published
  `PolyTimeComputable`) with `T₂[i, σ(i), x] = B_i(x)` for all `i ∈ S_k`, `x ∈ Ω_i`;
* (a) a probabilistic machine `T₁`, running in expected polynomial time (`LVAlg.IsExpPoly`), that on
  input `(i, v)` (`i ∈ S_k`, `v ∈ {0,1}`) selects `x ∈ Ω_i^v` with uniform probability: each
  `x ∈ Ω_i^v` (written as `k` bits) is output with probability `1/|Ω_i^v|`;
* (c) constructibility: a probabilistic machine running in expected polynomial time in `k` (input
  `1^k`) that, for every `k ∈ N'`, selects each pair `(i, σ(i))`, `i ∈ S_k`, with probability
  `1/|S_k|` (the pair written `encPair i σ(i)`).
The secret `σ(i)` is a bit string (the paper's natural number, written in binary). -/
def PredFamily.IsTrapdoorWith (F : PredFamily) (σ : List Bool → List Bool) : Prop :=
  (∃ Q : ℕ[X], ∀ k ∈ F.idx, ∀ i ∈ F.S k, (σ i).length < Q.eval i.length) ∧
  (∃ T₂ : List Bool → List Bool, QAlgorithms.Complexity.PolyTimeComputable T₂ ∧
    ∀ k ∈ F.idx, ∀ i ∈ F.S k, ∀ x ∈ F.Ω i,
      T₂ (encStr i ++ encStr (σ i) ++ encNat x) = [F.B i x]) ∧
  (∃ T₁ : LVAlg (fun a : List Bool × Bool => encStr a.1 ++ [a.2]), T₁.IsExpPoly ∧
    ∀ k ∈ F.idx, ∀ i ∈ F.S k, ∀ v : Bool, ∀ x ∈ F.Ωv i v,
      T₁.law (i, v) (bitsBE k x) = ((F.Ωv i v).card : ENNReal)⁻¹) ∧
  (∃ G : LVAlg unary, G.IsExpPoly ∧
    ∀ k ∈ F.idx, ∀ i ∈ F.S k, G.law k (encPair i (σ i)) = ((F.S k).card : ENNReal)⁻¹)

/-- `B` is an **unapproximable trapdoor predicate with secret `σ`**: the data of p. 277
(`PredFamily.WF`), clause (1) and clause (2) with secret `σ`. -/
def PredFamily.IsUTPWith (F : PredFamily) (σ : List Bool → List Bool) : Prop :=
  F.WF ∧ F.IsUnapproximable ∧ F.IsTrapdoorWith σ

/-- `B` is an **unapproximable trapdoor predicate (UTP)** (pp. 277–278): clauses (1), (2a), (2b),
(2c) hold for some secret function `σ`. -/
def PredFamily.IsUTP (F : PredFamily) : Prop := ∃ σ : List Bool → List Bool, F.IsUTPWith σ

end GMProbEnc


