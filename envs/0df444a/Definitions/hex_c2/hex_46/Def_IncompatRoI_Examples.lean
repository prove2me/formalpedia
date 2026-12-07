-- Prove2me | Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples
-- name    : IncompatRoI_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:19.906531+00:00
-- url     : https://prove2.me/theorems/c24617e0-c1c0-5436-9788-e2045ea86da4
-- title:
--   Identity families, depolarizing channel, cloner marginal (Eq. (5)), maximally entangled projectors $Q^{(i)}$, the POVMs $Z(\eta)$ (Eq. (12)) and (E20)
-- statement:
--   1. The family of $n$ identity channels $\{\mathrm{id}_{A\to A_i}\}_{i=1}^n$, each $A_i$ a copy of the $d$-dimensional system $A$.
--   2. The completely depolarizing channel $D(X)=\mathrm{Tr}[X]\,1/d$ and the marginal of the optimal symmetric universal $1\to n$ cloner (Eq. (5))
--   $$C=\eta\,\mathrm{id}+(1-\eta)D,\qquad \eta=\frac{n+d}{n(d+1)}.$$
--   3. The normalized maximally entangled projector $|\Phi\rangle\langle\Phi|_{A_iR}$, $|\Phi\rangle=d^{-1/2}\sum_k|k\rangle|k\rangle$, and $Q^{(i)}=|\Phi\rangle\langle\Phi|_{A_iR}\otimes1_{A_{j\ne i}}$ on $A_1\cdots A_nR$ (Appendix C).
--   4. The Pauli matrices and the unbiased qubit POVM (Eq. (12)) $Z(\eta)^{\pm1}=\tfrac12(1\pm\eta\sigma_z)$.
--   5. The six-outcome qubit POVM (E20) with effects $\tfrac{1-p}{3}|\pm a\rangle\langle\pm a|+\tfrac p6 1$, $a\in\{x,y,z\}$, $|\pm a\rangle$ the eigenvectors of $\sigma_a$.
--
--   These are the concrete channels and POVMs of Section 4.1, Section 6 and Appendices C, F.
--
--   **Formalization Note** The outcome $+1$ of $Z(\eta)$ is index $0$ and $-1$ is index $1$; the six effects of (E20) are indexed $+x,-x,+y,-y,+z,-z$. $|\pm a\rangle\langle\pm a|=\tfrac12(1\pm\sigma_a)$.
-- source:
--   arXiv:2605.11924v3, Eq. (5) (p. 6), Proposition 2 (p. 5), Appendix C (pp. 24-25), Eq. (12) (p. 9), Eq. (E20) (p. 32)

import Mathlib
import Definitions.hex_fe.hex_6e.Def_IncompatRoI_Basic

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-! # Identity channels, depolarizing channel, cloner marginal, maximally entangled projectors,
and the example POVMs (arXiv:2605.11924v3, Sections 4.1 and 6, Apps. C, F; pp. 5-6, 9, 24-25, 32) -/

section Channels

variable (A : Type) [Fintype A] [DecidableEq A]

/-- The family of `n` identity channels `{id_{A → A_i}}_{i=1}^n` (Propositions 2, 3), every output
system `A_i` being a copy of `A`. -/
def idFamily (n : ℕ) :
    (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix ((fun _ : Fin n => A) i) ((fun _ : Fin n => A) i) ℂ) :=
  fun _ => LinearMap.id

/-- The completely depolarizing channel (p. 6) `D(X) = Tr[X] 1/d`, `d = dim H_A`. -/
noncomputable def depolarizing : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  (Matrix.traceLinearMap A ℂ ℂ).smulRight (((Fintype.card A : ℂ))⁻¹ • (1 : Matrix A A ℂ))

/-- The parameter `η = (n + d) / (n (d + 1))` of Eq. (5) (p. 6), `d = dim H_A`. -/
noncomputable def clonerEta (n : ℕ) : ℝ :=
  ((n : ℝ) + Fintype.card A) / ((n : ℝ) * ((Fintype.card A : ℝ) + 1))

/-- Eq. (5) (p. 6): the marginal channel of the optimal symmetric universal `1 → n` cloner,
`C = η id + (1 - η) D` with `η = (n + d)/(n(d + 1))`. -/
noncomputable def clonerMarginal (n : ℕ) : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  ((clonerEta A n : ℝ) : ℂ) • LinearMap.id + ((1 - clonerEta A n : ℝ) : ℂ) • depolarizing A

/-- The normalized maximally entangled projector `|Φ⟩⟨Φ|_{A_i R}` on `A ⊗ R` (`R ≃ A`, indexed by
`A`), `|Φ⟩ = d^{-1/2} Σ_k |k⟩|k⟩`: entries `(1/d) δ_{a r} δ_{a' r'}`. -/
noncomputable def maxEntProj : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card A : ℂ))⁻¹ else 0

/-- App. C, p. 25: `Q^(i)_{A_1⋯A_nR} = |Φ⟩⟨Φ|_{A_iR} ⊗ 1_{A_{j≠i}}` on `A_1 ⋯ A_n R`, every `A_j`
and `R` copies of `A`. -/
noncomputable def projQ (n : ℕ) (i : Fin n) :
    Matrix (((j : Fin n) → (fun _ : Fin n => A) j) × A) (((j : Fin n) → (fun _ : Fin n => A) j) × A) ℂ :=
  embedLocal (B := fun _ : Fin n => A) i (maxEntProj A)

end Channels

section Qubit

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z` (`σ_z`), in the standard basis `|0⟩, |1⟩`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- **Eq. (12)** (p. 9): the unbiased binary qubit POVM `Z(η)^{±1} = ½(1 ± η σ_z)`; the outcome
`+1` is index `0`, the outcome `-1` is index `1`. -/
noncomputable def zPOVM (η : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun j => (1 / 2 : ℂ) • (1 + (((if j = 0 then η else -η : ℝ)) : ℂ) • pauliZ)

/-- The six Pauli eigenprojectors `|±a⟩⟨±a| = ½(1 ± σ_a)`, indexed
`0 ↦ +x, 1 ↦ -x, 2 ↦ +y, 3 ↦ -y, 4 ↦ +z, 5 ↦ -z`. -/
noncomputable def pauliEigenProj : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(1 / 2 : ℂ) • (1 + pauliX), (1 / 2 : ℂ) • (1 - pauliX),
    (1 / 2 : ℂ) • (1 + pauliY), (1 / 2 : ℂ) • (1 - pauliY),
    (1 / 2 : ℂ) • (1 + pauliZ), (1 / 2 : ℂ) • (1 - pauliZ)]

/-- **Eq. (E20)** (p. 32): the six-outcome qubit POVM with effects
`((1 - p)/3) |±a⟩⟨±a| + (p/6) 1_A`, `a ∈ {x, y, z}`. -/
noncomputable def e20POVM (p : ℝ) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k => (((1 - p) / 3 : ℝ) : ℂ) • pauliEigenProj k + ((p / 6 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

end Qubit

end IncompatRoI


