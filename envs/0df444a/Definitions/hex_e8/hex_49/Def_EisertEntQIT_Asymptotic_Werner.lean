-- Prove2me | Definitions.hex_e8.hex_49.Def_EisertEntQIT_Asymptotic_Werner
-- name    : EisertEntQIT_Asymptotic_Werner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:07.130349+00:00
-- url     : https://prove2.me/theorems/e849be1e-e165-5420-9e41-4b06db93a35d
-- title:
--   Werner states: the swap $\pi$, $\pi_s=(1+\pi)/2$, $\pi_a=(1-\pi)/2$, $\sigma_s$, $\sigma_a$ (2.62)–(2.63), $\sigma=\lambda\sigma_s+(1-\lambda)\sigma_a$, and the symmetric candidates $\rho_n$ (2.73)
-- statement:
--   On $\mathcal H=\mathbb C^N\otimes\mathbb C^N$ (p. 34): $\pi$ is the permutation operator interchanging the two parties, $\pi|i\rangle|j\rangle=|j\rangle|i\rangle$; $\pi_s=(1+\pi)/2$, $\pi_a=(1-\pi)/2$ (2.62); $\sigma_s=\pi_s/\operatorname{tr}[\pi_s]$, $\sigma_a=\pi_a/\operatorname{tr}[\pi_a]$ (2.63); the Werner state $\sigma=\lambda\sigma_s+(1-\lambda)\sigma_a$.
--
--   For $n\ge0$ and weights $p_0,\dots,p_n$, the symmetric candidate of Eq. (2.73) is
--   $$\rho_n=\sum_{k=0}^n\frac{p_k}{\binom nk}\sum_{S\subseteq\{1,\dots,n\},\ |S|=k}\ \bigotimes_{i=1}^n\sigma_{(i)},\qquad \sigma_{(i)}=\sigma_a\ (i\in S),\ \sigma_s\ (i\notin S),$$
--   on $\mathcal H^{\otimes n}$ with Alice holding her $n$ systems: the uniform mixture over the $\binom nk$ placements of $\sigma_a^{\otimes k}\otimes\sigma_s^{\otimes(n-k)}$ among the copies, weighted by $p_k$; equivalently $\sum_k\frac{p_k}{n!}\sum_{\pi\in S_n}(\pi\otimes\pi)(\sigma_a^{\otimes k}\otimes\sigma_s^{\otimes(n-k)})(\pi\otimes\pi)^\dagger$.
--
--   **Formalization Note** The printed (2.73) writes $\frac{p_k}{\binom nk}\sum_{\pi\in S_n}(\pi\otimes\pi)(\cdot)(\pi\otimes\pi)$; summed over all of $S_n$ this has trace $\sum_kp_k\,k!(n-k)!$, which is not $1$ for $n\ge2$ (e.g. $p=(1,0,0)$, $n=2$ gives trace $2$), while the lemma calls $\rho_n$ a state. The definition uses the reading in which $1/\binom nk$ normalizes the sum over the $\binom nk$ distinct placements (see Lemma 2.12). The explicit forms (2.74)–(2.75) for $N=3$ are not used (as printed their traces are $3/2$ and $2$); $\sigma_s,\sigma_a$ are defined by (2.63).
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Eqs. (2.62)–(2.63), (2.73), pp. 34–36

import Mathlib
import Definitions.hex_e2.hex_47.Def_EisertEntQIT_Asymptotic_Basic

/-!
# Werner states: the swap `π`, the projections `π_s`, `π_a`, the states `σ_s`, `σ_a`,
# `σ = λσ_s + (1 − λ)σ_a`, and the symmetric candidates `ρ_n` (Eisert, §2.2.5)

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Eqs. (2.62)–(2.63),
(2.73), pp. 34–36, PDF 44–46. `H = ℂ^N ⊗ ℂ^N` is indexed by `Fin N × Fin N`, Alice first.
-/

namespace EisertEntQIT.Asymptotic

open Matrix

variable {N : ℕ}

/-- The permutation (swap) operator `π` that interchanges the states of both parties,
`π|i⟩|j⟩ = |j⟩|i⟩` (p. 34, PDF 44). -/
def swapOp (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun x y => if x = y.swap then 1 else 0

/-- `π_s = (1 + π)/2`, the projection on the symmetric subspace (Eq. (2.62)). -/
noncomputable def projSym (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (1 / 2 : ℂ) • (1 + swapOp N)

/-- `π_a = (1 − π)/2`, the projection on the antisymmetric subspace (Eq. (2.62)). -/
noncomputable def projAnti (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (1 / 2 : ℂ) • (1 - swapOp N)

/-- `σ_s = π_s / tr[π_s]` (Eq. (2.63), p. 34, PDF 44). -/
noncomputable def sigmaSym (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((projSym N).trace)⁻¹ • projSym N

/-- `σ_a = π_a / tr[π_a]` (Eq. (2.63), p. 34, PDF 44); a state for `N ≥ 2`. -/
noncomputable def sigmaAnti (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((projAnti N).trace)⁻¹ • projAnti N

/-- The Werner state `σ = λσ_s + (1 − λ)σ_a` (p. 34, PDF 44; p. 35, PDF 45). -/
noncomputable def werner (N : ℕ) (lam : ℝ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (lam : ℂ) • sigmaSym N + ((1 - lam : ℝ) : ℂ) • sigmaAnti N

/-- The symmetric candidate `ρ_n` of Eq. (2.73) (p. 36, PDF 46), for weights `p_0, …, p_n`:
`ρ_n = ∑_{k=0}^n (p_k / C(n,k)) ∑_{S ⊆ {1,…,n}, |S| = k} ⊗_{i=1}^n σ_{(i)}`, with
`σ_{(i)} = σ_a` for `i ∈ S` and `σ_s` otherwise; i.e. the uniform mixture over the `C(n,k)`
placements of `σ_a^{⊗k} ⊗ σ_s^{⊗(n−k)}` among the `n` copies, weighted by `p_k`. Equivalently
`∑_k (p_k / n!) ∑_{π ∈ S_n} (π ⊗ π)(σ_a^{⊗k} ⊗ σ_s^{⊗(n−k)})(π ⊗ π)†`, `π` permuting the copies on
Alice's and on Bob's side. -/
noncomputable def symCandidate (N n : ℕ) (p : Fin (n + 1) → ℝ) :
    Matrix ((Fin n → Fin N) × (Fin n → Fin N)) ((Fin n → Fin N) × (Fin n → Fin N)) ℂ :=
  ∑ k : Fin (n + 1), ((p k / (n.choose k : ℝ) : ℝ) : ℂ) •
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = (k : ℕ)),
      tensFamily (fun i : Fin n => if i ∈ S then sigmaAnti N else sigmaSym N)

end EisertEntQIT.Asymptotic


