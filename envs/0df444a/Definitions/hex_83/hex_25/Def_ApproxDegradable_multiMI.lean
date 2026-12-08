-- Prove2me | Definitions.hex_83.hex_25.Def_ApproxDegradable_multiMI
-- name    : ApproxDegradable_multiMI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:23.229592+00:00
-- url     : https://prove2.me/theorems/83258048-f229-5e35-96a1-602467ca1cf0
-- title:
--   Multivariate mutual information $I(A_1:\dots:A_n)$
-- statement:
--   For $n$ systems and a state $\rho_{A_1\dots A_n}$ (p. 7):
--   $$I(A_1:\dots:A_n)_\rho=\sum_{i=1}^nH(A_i)_\rho-H(A_1\dots A_n)_\rho.$$
--   The state is written on $X\otimes\bigotimes_{k\in K}A_k$, with one distinguished system $X$ (in Lemma 3.5 the system $B_j$ or $E_j$ at position $j$) as the first factor and the others as a dependent product over a finite index set $K$ (in Lemma 3.5, $K=\{i\in[n]:i\ne j\}$); $I=H(X)+\sum_{k\in K}H(A_k)-H(XA_K)$. The marginal on $A_{k_0}$ is the partial trace over all other factors.
--
--   **Formalization Note** The sum is symmetric in the systems, so writing system $j$ first is a relabelling of tensor factors. Entropies in bits (published `vnEntropy`).
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, p. 7

import Mathlib
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics

/-!
Sutter, Scholz, Winter, Renner, *Approximate Degradable Quantum Channels*, arXiv:1412.0980v3,
p. 7: "let us define a multivariate mutual information for n quantum systems A1, …, An and a state
ρ_{A1A2…An} ∈ D(⊗ⁿᵢ₌₁ Aᵢ) as I(A1 : A2 : … : An)_ρ := ∑ⁿᵢ₌₁ H(Aᵢ)_ρ − H(A1A2…An)_ρ."

Entropies are the published `ZeroCapacityChannels.vnEntropy` (bits), partial traces its
`ptraceLeft`/`ptraceRight`.
-/

open Matrix

namespace ApproxDegradable

open Classical in
/-- The reduced state on the factor `k₀` of a state on `⊗_k β_k` (index type the dependent
functions `∀ k, β k`): the partial trace over all other factors,
`(ρ_{k₀})_{x,y} = ∑ ρ_{f,g}` over `f, g` with `f k₀ = x`, `g k₀ = y` and `f k = g k` for `k ≠ k₀`. -/
noncomputable def piMarginal {K : Type} [Fintype K] [DecidableEq K] {β : K → Type}
    [∀ k, Fintype (β k)] (ρ : Matrix (∀ k, β k) (∀ k, β k) ℂ) (k₀ : K) :
    Matrix (β k₀) (β k₀) ℂ :=
  Matrix.of fun x y => ∑ f, ∑ g,
    if f k₀ = x ∧ g k₀ = y ∧ ∀ k, k ≠ k₀ → f k = g k then ρ f g else 0

/-- The multivariate mutual information `I(X : A_{k} : … ) = H(X) + ∑_k H(A_k) − H(X A_…)`
(p. 7) of a state on `X ⊗ (⊗_{k ∈ K} A_k)`, the system `X` written as the first factor and the
other systems `A_k` (`k ∈ K`) as the factors of a dependent product. With `K = {i : Fin n // i ≠ j}`
this is the paper's `I(A1 : … : A_{j−1} : X_j : A_{j+1} : … : An)` (the sum is the same in any
order of the systems). -/
noncomputable def multiMIAt {c : Type} [Fintype c] [DecidableEq c] {K : Type} [Fintype K]
    [DecidableEq K] {β : K → Type} [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
    (ρ : Matrix (c × ∀ k, β k) (c × ∀ k, β k) ℂ) : ℝ :=
  ZeroCapacityChannels.vnEntropy (ZeroCapacityChannels.ptraceRight ρ) +
    ∑ k, ZeroCapacityChannels.vnEntropy (piMarginal (ZeroCapacityChannels.ptraceLeft ρ) k) -
    ZeroCapacityChannels.vnEntropy ρ

end ApproxDegradable


