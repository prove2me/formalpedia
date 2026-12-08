-- Prove2me | Definitions.hex_63.hex_c1.Def_QCTradeoff_AVS
-- name    : QCTradeoff_AVS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:16.625584+00:00
-- url     : https://prove2.me/theorems/63c1855f-ab6d-52f4-a6d6-583e884b0a8a
-- title:
--   Arbitrarily varying sources: AVS codes, $Q^*(R,\mathcal P)$ and $M(E,\mathcal P,R)$
-- statement:
--   Let $E=\{|\phi_i\rangle\}_{i\in\iota}$ be a finite set of pure states and $\mathcal P$ a set of probability distributions on $\iota$. For $p_1,\dots,p_n\in\mathcal P$ the product distribution is $p^n(I)=p_1(i_1)\cdots p_n(i_n)$ (Eq. (101)). $(R,Q)$ is **AVS-attainable** if for all $\epsilon,\delta>0$ there is $N$ such that for every $n>N$ some visible code of block length $n$ has
--   $$\sum_Ip^n(I)F\big(|\phi_I\rangle\langle\phi_I|,(D\circ E)(I)\big)\ge1-\epsilon\quad\text{for every }p^n\in\mathcal P^n\ (\text{Eq. }(102))$$
--   and $\mathrm{csupp}\le R+\delta$, $\mathrm{qsupp}\le Q+\delta$. $Q^*(R,\mathcal P)$ is the infimum of the $Q$ with $(R,Q)$ AVS-attainable. With $M(E,p,R)$ the function $M$ of the ensemble $\{|\phi_i\rangle,p_i\}$,
--   $$M(E,\mathcal P,R)=\sup_{p\in\mathrm{conv}(\mathcal P)}M(E,p,R)\quad(\text{Eq. }(103)).$$
--
--   **Formalization Note** Distributions are vectors in $\mathbb R^\iota$; theorems assume $\mathcal P\subseteq$ the standard simplex. `convexHull ℝ P` is the convex hull. The supremum is a real `sSup`; the set is bounded above by $\log d$ and, for $\mathcal P=\varnothing$, empty with `sSup ∅ = 0`, which matches $Q^*(R,\varnothing)=0$ (no fidelity constraint, $d_B=1$).
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Section 6, pp. 28-29, Eqs. (101)-(103)

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

/-!
Arbitrarily varying sources (Hayden, Jozsa, Winter, *Trading quantum for classical resources in
quantum data compression*, arXiv:quant-ph/0204038v1, Section 6, pp. 28-29, Eqs. (101)-(103)).

`E` is a finite family of states `ψ : ι → ℂ^H` and `P` a set of probability distributions on `ι`
(a subset of the standard simplex, assumed by the theorems). An AVS code must reach average fidelity
`1 − ε` under every product `p_1 ⊗ ⋯ ⊗ p_n` with `p_k ∈ P`.
-/

namespace QCTradeoff

/-- The product distribution `pⁿ(I) = p_1(i_1) ⋯ p_n(i_n)` (Eq. (101)). -/
def prodDist {ι : Type} {n : ℕ} (ps : Fin n → ι → ℝ) (I : Fin n → ι) : ℝ :=
  ∏ k, ps k (I k)

/-- **AVS compressibility** (Section 6, p. 29: Definition 2.4 with the fidelity condition (102)):
for all `ε, δ > 0` there is `N` such that for every `n > N` some visible code of block length `n`
has `∑_I pⁿ(I) F(ϕ_I, (D ∘ E)(I)) ≥ 1 − ε` for every `pⁿ = p_1 ⊗ ⋯ ⊗ p_n` with all `p_k ∈ P`, and
rates `csupp ≤ R + δ`, `qsupp ≤ Q + δ`. -/
def AVSCanCompress {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (ψ : ι → H → ℂ)
    (P : Set (ι → ℝ)) (R Q : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n > N, ∃ c : VisibleCode ι H n,
    (∀ ps : Fin n → ι → ℝ, (∀ k, ps k ∈ P) → 1 - ε ≤ c.avgFid ψ (prodDist ps)) ∧
    c.csupp ≤ R + δ ∧ c.qsupp ≤ Q + δ

/-- The AVS trade-off function `Q*(R, P)`: the infimum of the `Q` with `(R, Q)` attainable
(Section 6, p. 29). -/
noncomputable def QstarAVS {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H]
    (ψ : ι → H → ℂ) (P : Set (ι → ℝ)) (R : ℝ) : ℝ :=
  sInf {Q : ℝ | AVSCanCompress ψ P R Q}

/-- **`M(E, P, R) = sup_{p ∈ conv(P)} M(E, p, R)`** (Eq. (103)), where `M(E, p, R)` is `M` of the
ensemble with states `ψ` and probabilities `p`. -/
noncomputable def MAVS {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (ψ : ι → H → ℂ)
    (P : Set (ι → ℝ)) (R : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ p ∈ convexHull ℝ P, x = Mfun ⟨ψ, p⟩ R}

end QCTradeoff


