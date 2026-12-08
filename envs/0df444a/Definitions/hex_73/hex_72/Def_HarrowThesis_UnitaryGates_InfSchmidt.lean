-- Prove2me | Definitions.hex_73.hex_72.Def_HarrowThesis_UnitaryGates_InfSchmidt
-- name    : HarrowThesis_UnitaryGates_InfSchmidt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:39:55.265474+00:00
-- url     : https://prove2.me/theorems/73724d27-a1a4-562f-8658-8e372d850d3f
-- title:
--   States of $\ell^2(\mathbb N)\otimes\ell^2(\mathbb N)$ with countable Schmidt decomposition, finite entanglement, reduced operators and the trace norm (Lemma 2.7)
-- statement:
--   For Lemma 2.7 only (pp. 58–59), $\mathcal H_A=\mathcal H_B=\ell^2(\mathbb N)$ and $\mathcal H_A\otimes\mathcal H_B=\ell^2(\mathbb N\times\mathbb N)$; a vector is a function $\mathbb N\times\mathbb N\to\mathbb C$ with squared norm $\sum_z|v_z|^2\in[0,\infty]$ (`l2NormSqInf`). `HasCountableSchmidt ψ λ α β`: $\lambda_i\ge0$, $\sum_i\lambda_i=1$, $(\alpha_i)$, $(\beta_i)$ orthonormal in $\ell^2(\mathbb N)$, and $\psi=\sum_i\sqrt{\lambda_i}|\alpha_i\rangle|\beta_i\rangle$ coordinatewise (p. 58). `HasFiniteEntanglement λ`: $E(\psi)=\sum_i-\lambda_i\log\lambda_i<\infty$. `IsSumOfProducts ϕ r`: $\phi=\sum_{i=1}^r|a_i\rangle|b_i\rangle$ (so $\mathrm{Sch}(\phi)\le r$). `reducedFstInf` is the matrix of $\operatorname{Tr}_B|\psi\rangle\langle\psi|$; `traceNormInf X` is $\sup_N\|P_NXP_N\|_1\in[0,\infty]$, which is the trace norm $\operatorname{Tr}\sqrt{X^\dagger X}$ for trace-class $X$.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 2.7 and its proof, pp. 58–59

import Mathlib
import Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt

/-!
# Bipartite states with countably many Schmidt terms (Harrow, Lemma 2.7)

Harrow, arXiv:quant-ph/0512255v1, §2.2, pp. 58–59 (the one place of the thesis with
infinite-dimensional ancillas). `H_A = H_B = ℓ²(ℕ)` and `H_A ⊗ H_B = ℓ²(ℕ × ℕ)`; a vector is a
function `ℕ × ℕ → ℂ`, and its squared norm is computed in `ℝ≥0∞` (so it is `∞`, never a junk
value, off `ℓ²`).
-/

open scoped Matrix ComplexOrder ComplexConjugate ENNReal

namespace HarrowThesis.UnitaryGates

/-- Squared `ℓ²` norm `Σ_z |v_z|² ∈ [0, ∞]` of a vector `v : ℕ × ℕ → ℂ` (`∞` off `ℓ²`). -/
noncomputable def l2NormSqInf (v : ℕ × ℕ → ℂ) : ℝ≥0∞ :=
  ∑' z, (‖v z‖₊ : ℝ≥0∞) ^ 2

/-- `ψ ∈ ℓ²(ℕ × ℕ)` has the **countable Schmidt decomposition**
`|ψ⟩ = Σ_{i=1}^∞ √λ_i |α_i⟩|β_i⟩` (p. 58): `λ_i ≥ 0`, `Σ_i λ_i = 1`, `(α_i)`, `(β_i)`
orthonormal families in `ℓ²(ℕ)` (`Σ_j \overline{α_i(j)} α_{i′}(j) = δ_{ii′}`), and the series
converges to `ψ` coordinatewise (it converges absolutely in each coordinate, by Bessel's
inequality). Zero coefficients are allowed, so states with finitely many Schmidt terms are
included. -/
def HasCountableSchmidt (ψ : ℕ × ℕ → ℂ) (lam : ℕ → ℝ) (α β : ℕ → ℕ → ℂ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ HasSum lam 1 ∧
    (∀ i i', HasSum (fun j => star (α i j) * α i' j) (if i = i' then 1 else 0)) ∧
    (∀ i i', HasSum (fun j => star (β i j) * β i' j) (if i = i' then 1 else 0)) ∧
    ∀ z : ℕ × ℕ, HasSum (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ) * (α i z.1 * β i z.2)) (ψ z)

/-- `E(ψ) < ∞` for a state with Schmidt coefficients `λ`: the entropy of entanglement
`E(ψ) = H(Tr_B ψ) = Σ_i −λ_i log λ_i` (p. 55) is a convergent series. -/
def HasFiniteEntanglement (lam : ℕ → ℝ) : Prop :=
  Summable (fun i => Real.negMulLog (lam i))

/-- `ϕ ∈ ℓ²(ℕ × ℕ)` is a sum of `r` product vectors, `ϕ = Σ_{i=1}^r |a_i⟩|b_i⟩`; the least such `r`
is the Schmidt number `Sch(ϕ)` (p. 55), so "finite Schmidt number" means that some `r` exists. -/
def IsSumOfProducts (ϕ : ℕ × ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ (a b : Fin r → ℕ → ℂ), ϕ = fun z => ∑ i, a i z.1 * b i z.2

/-- Alice's reduced operator `Tr_B |ψ⟩⟨ψ|` of `ψ ∈ ℓ²(ℕ × ℕ)`, as a matrix on `ℕ`:
`(ψ_A)_{j j′} = Σ_k ψ_{j k} \overline{ψ_{j′ k}}` (absolutely convergent for `ψ ∈ ℓ²`). -/
noncomputable def reducedFstInf (ψ : ℕ × ℕ → ℂ) : ℕ → ℕ → ℂ :=
  fun j j' => ∑' k, ψ (j, k) * star (ψ (j', k))

/-- Trace norm `‖X‖₁ ∈ [0, ∞]` of an operator on `ℓ²(ℕ)` given by its matrix: the supremum of the
trace norms of the compressions `P_N X P_N` to the first `N` basis vectors. For a trace-class
`X` this is `Tr √(X†X)` (compressions do not increase `‖·‖₁` and converge in it); otherwise it is
`∞`. -/
noncomputable def traceNormInf (X : ℕ → ℕ → ℂ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (HarrowThesis.Resources.traceNorm (fun i j : Fin N => X i j))

end HarrowThesis.UnitaryGates


