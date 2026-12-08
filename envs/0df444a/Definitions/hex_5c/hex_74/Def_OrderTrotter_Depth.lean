-- Prove2me | Definitions.hex_5c.hex_74.Def_OrderTrotter_Depth
-- name    : OrderTrotter_Depth
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:58.279841+00:00
-- url     : https://prove2.me/theorems/5c74b58d-f42c-5622-a092-0a3d9868d8cf
-- title:
--   Single-stage circuit depth and the longest constant run of a pattern
-- statement:
--   A single stage $\prod_{j=1}^ne^{-iH_{\pi(j)}\delta}$ has one 2-qubit gate per term. A layering assigns gate $k$ a layer $\lambda(k)$; for $1\le k\le n-1$ the gates of $H_k$ and $H_{k+1}$ share a qubit and must satisfy $\lambda(k)<\lambda(k+1)$ if $k$ precedes $k+1$ in the stage and $\lambda(k+1)<\lambda(k)$ otherwise; other pairs act on disjoint qubits. The depth is the least $d$ such that a layering into $\{1,\dots,d\}$ exists. The longest run of $c=(c_1,\dots,c_{n-1})$ is $\max\{l-j+1:1\le j\le l\le n-1,\ c_j=\dots=c_l\}$ ($0$ if empty).
--
--   **Formalization Note** The paper uses depth without defining it; this is the standard depth of a circuit of 2-qubit gates (only gates sharing a qubit are ordered).
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 8, p. 15 (the paper defines no depth)

import Mathlib
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern

set_option autoImplicit false

/-!
Circuit depth of a single stage of a permuted Suzuki formula (arXiv:2610.03672v1, Section V,
Lemma 8, p. 15). The paper does not define depth; this is the standard notion.

A single stage is `∏_{j=1}^{n} e^{−i H_{π(j)} δ}`: one 2-qubit gate per term `H_k`, in the order
`π(1), …, π(n)`. A layering assigns each gate a layer `λ(k) ≥ 1`; gates sharing a qubit (terms
`k`, `k+1`) must be in different layers in their stage order (`λ(k) < λ(k+1)` iff `k` precedes
`k + 1`); gates on terms `|a − b| ≥ 2` act on disjoint qubits and are unconstrained. The depth is
the least number of layers.
-/

namespace OrderTrotter

/-- `λ` is a valid layering of the stage of `π`: for `1 ≤ k ≤ n − 1`, the gates of `H_k` and
`H_{k+1}` (which share qubit `k + 1`) are in layers ordered as in the stage. -/
def IsLayering {n : ℕ} (π : Equiv.Perm (Fin n)) (lay : ℕ → ℕ) : Prop :=
  ∀ k, 1 ≤ k → k + 1 ≤ n →
    (pos π k < pos π (k + 1) → lay k < lay (k + 1)) ∧
    (pos π (k + 1) < pos π k → lay (k + 1) < lay k)

/-- The minimum circuit depth of a single stage of `S^{(p)}_π`: the least `d` such that some valid
layering puts every gate in a layer in `{1, …, d}`. -/
noncomputable def stageDepth {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf {d : ℕ | ∃ lay : ℕ → ℕ, IsLayering π lay ∧ ∀ k, 1 ≤ k → k ≤ n → 1 ≤ lay k ∧ lay k ≤ d}

/-- The length of the longest all-0 or all-1 substring of `c = (c_1, …, c_{n−1})`:
`max {l − j + 1 : 1 ≤ j ≤ l ≤ n − 1, c_j = c_{j+1} = ⋯ = c_l}` (`0` if `n ≤ 1`). -/
def longestRun (n : ℕ) (c : ℕ → Bool) : ℕ :=
  ((Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
      (fun jl => jl.1 ≤ jl.2 ∧ ∀ i ∈ Finset.Icc jl.1 jl.2, c i = c jl.1)).sup
    (fun jl => jl.2 - jl.1 + 1)

end OrderTrotter


