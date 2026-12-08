-- Prove2me | Definitions.hex_4b.hex_80.Def_ExpProductFormula_Spin
-- name    : ExpProductFormula_Spin
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:12.262248+00:00
-- url     : https://prove2.me/theorems/4b80df2c-7c6a-53aa-b144-5d11c2116769
-- title:
--   Pauli matrices, spin precession H = σᶻ + Γσˣ, x coth x, γ(a), δ(a), the transverse Ising model (148) and the classical Hamiltonian (159)
-- statement:
--   Definitions of Eqs. (26)–(27), Sect. 5.6 and Appendix B (pp. 4, 16–20). Pauli matrices $\sigma^x,\sigma^y,\sigma^z$ in the basis (up, down); $H=\sigma^z+\Gamma\sigma^x$ (26) and $\psi(0)=(1,0)^T$ (27); $\sigma=\pm1$ for the basis states; $x\coth x$ (value $1$ at $0$) and $x(1+e^{-x})/(1-e^{-x})$ (value $2$ at $0$) of (135)–(141); $\gamma(a)=-\tfrac12\log\tanh a$ and $\delta(a)=\tfrac12\log(\tfrac12\sinh2a)$, the paper's $\gamma_n,\delta_n$ at $a=\beta\Gamma/n$ (157); for a finite set of sites, $\sigma^z_i$ and $\sigma^x_i$ on the configuration basis, $A=-\sum_{\langle i,j\rangle}J_{ij}\sigma^z_i\sigma^z_j$ (bonds a finite set of pairs) and $B=-\Gamma\sum_i\sigma^x_i$ (148); and $-\beta H_n=\frac\beta n\sum_{m=0}^{n-1}\sum_{\langle i,j\rangle}J_{ij}\sigma^{(m)}_i\sigma^{(m)}_j+\gamma_n\sum_{m=0}^{n-1}\sum_i\sigma^{(m)}_i\sigma^{(m+1)}_i$ with $\sigma^{(n)}\equiv\sigma^{(0)}$ (159).
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (26)–(27), (130)–(141), (148)–(159), pp. 4, 16–20

import Mathlib

set_option autoImplicit false

/-!
# Pauli matrices, the transverse Ising model and its Suzuki–Trotter mapping

Hatano and Suzuki, arXiv:math-ph/0506007v1, Eq. (26) (p. 4), Sect. 5.6 (Eqs. (130)–(141),
pp. 16–17) and Appendix B (Eqs. (148)–(159), pp. 18–20).

Single-spin matrices are indexed by `Fin 2` with `0` the up state `σ = +1` and `1` the down state
`σ = −1` (the order of rows and columns in Eqs. (26) and (154)). Many-spin states are
configurations `Λ → Fin 2` over a finite set of sites `Λ`, the eigenbasis of every `σᶻᵢ`
(Eq. (150)).
-/

noncomputable section

namespace ExpProductFormula

open Matrix

/-- The Pauli matrix `σˣ`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σʸ`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σᶻ`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The spin-precession Hamiltonian `H = σᶻ + Γσˣ = [[1, Γ], [Γ, −1]]` of Eq. (26) (p. 4). -/
def spinH (Γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := sigmaZ + (Γ : ℂ) • sigmaX

/-- The up-spin state `ψ(0) = (1, 0)ᵀ` of Eq. (27) (p. 4). -/
def upState : Fin 2 → ℂ := ![1, 0]

/-- The spin value `σ = ±1` of a basis state: `0 ↦ +1` (up), `1 ↦ −1` (down). -/
def spinVal : Fin 2 → ℝ := ![1, -1]

/-- `x coth x`, extended by its limit `1` at `x = 0` (Eqs. (140)–(141), p. 17). -/
def xCothX (x : ℝ) : ℝ := if x = 0 then 1 else x * Real.cosh x / Real.sinh x

/-- The even function `x(1 + e^{−x})/(1 − e^{−x})` of Eq. (135) (p. 17), extended by its limit
`2` at `x = 0`. -/
def evenFun (x : ℝ) : ℝ := if x = 0 then 2 else x * (1 + Real.exp (-x)) / (1 - Real.exp (-x))

/-- `γ(a) = −(1/2) log tanh a`; the paper's `γₙ` of Eq. (157) is `gammaT (βΓ/n)`. -/
def gammaT (a : ℝ) : ℝ := -(1 / 2) * Real.log (Real.tanh a)

/-- `δ(a) = (1/2) log((1/2) sinh 2a)`; the paper's `δₙ` of Eq. (157) is `deltaT (βΓ/n)`. -/
def deltaT (a : ℝ) : ℝ := (1 / 2) * Real.log ((1 / 2) * Real.sinh (2 * a))

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `σᶻᵢ` on the configuration basis: diagonal with entry `σ_i = ±1` (Eq. (150)). -/
def sigmaZAt (i : Λ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  Matrix.diagonal fun σ => ((spinVal (σ i) : ℝ) : ℂ)

/-- The configuration `σ` with the spin at site `i` flipped. -/
def flipAt (i : Λ) (σ : Λ → Fin 2) : Λ → Fin 2 := Function.update σ i (σ i + 1)

/-- `σˣᵢ` on the configuration basis: `⟨σ|σˣᵢ|τ⟩ = 1` if `τ` is `σ` with site `i` flipped, `0`
otherwise. -/
def sigmaXAt (i : Λ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  fun σ τ => if τ = flipAt i σ then 1 else 0

/-- The diagonal part `A = −∑_{⟨i,j⟩} J_{ij} σᶻᵢ σᶻⱼ` of the transverse Ising model (148), with
the bonds `⟨i,j⟩` listed in a finite set `P` of ordered pairs and couplings `J`. -/
def isingA (P : Finset (Λ × Λ)) (J : Λ × Λ → ℝ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  -∑ b ∈ P, ((J b : ℝ) : ℂ) • (sigmaZAt b.1 * sigmaZAt b.2)

/-- The transverse-field part `B = −Γ ∑ᵢ σˣᵢ` of the transverse Ising model (148). -/
def isingB (Γ : ℝ) : Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  -((Γ : ℂ) • ∑ i : Λ, sigmaXAt i)

/-- The classical Hamiltonian of Eq. (159) (p. 20), in the paper's form `−βHₙ`, for `n` layers of
configurations `σ⁽ᵐ⁾ = σ m` (`m : Fin n`) with periodic boundary conditions `σ⁽ⁿ⁾ ≡ σ⁽⁰⁾`
(`finRotate n m` is `m + 1 mod n`):
`−βHₙ = (β/n) ∑ₘ ∑_{⟨i,j⟩} J_{ij} σ⁽ᵐ⁾ᵢ σ⁽ᵐ⁾ⱼ + γₙ ∑ₘ ∑ᵢ σ⁽ᵐ⁾ᵢ σ⁽ᵐ⁺¹⁾ᵢ`, `γₙ = gammaT (βΓ/n)`. -/
def negBetaH (P : Finset (Λ × Λ)) (J : Λ × Λ → ℝ) (β Γ : ℝ) (n : ℕ)
    (σ : Fin n → Λ → Fin 2) : ℝ :=
  (β / n) * ∑ m : Fin n, ∑ b ∈ P, J b * spinVal (σ m b.1) * spinVal (σ m b.2) +
    gammaT (β * Γ / n) * ∑ m : Fin n, ∑ i : Λ, spinVal (σ m i) * spinVal (σ (finRotate n m) i)

end ExpProductFormula


