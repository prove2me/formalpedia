-- Prove2me | Definitions.hex_4e.hex_eb.Def_HastingsSuperadd_Entropy
-- name    : HastingsSuperadd_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:56.311713+00:00
-- url     : https://prove2.me/theorems/4eebf0c5-6d57-50ab-aea6-1dbfabb5151a
-- title:
--   Von Neumann entropy $H(\rho)=-\operatorname{Tr}\rho\ln\rho$ and minimum output entropy $H^{\min}$
-- statement:
--   For a Hermitian $n\times n$ matrix $\rho$ with eigenvalues $p_1,\dots,p_n$, the von Neumann entropy in nats is
--   $$H(\rho)=-\operatorname{Tr}\rho\ln\rho=\sum_i -p_i\ln p_i ,\qquad 0\ln 0=0 .$$
--   For $\psi\in\mathbb C^n$ with $\sum_a|\psi_a|^2=1$, the pure state $|\psi\rangle\langle\psi|$ is the matrix $(\psi_a\overline{\psi_b})_{a,b}$. The **minimum output entropy** of a map $\Phi$ from $n\times n$ to $m\times m$ matrices is
--   $$H^{\min}(\Phi)=\min_{|\psi\rangle}H\big(\Phi(|\psi\rangle\langle\psi|)\big),$$
--   the minimum over all unit vectors of the input space. When the input space is a tensor product $\mathbb C^N\otimes\mathbb C^N$, entangled unit vectors are included.
--
--   **Formalization Note** The minimum is written as an infimum. For a channel with a nonempty input space it is attained, because the unit sphere is compact and the output entropy is continuous. On a non-Hermitian matrix the entropy is set to $0$; channel outputs are always Hermitian, so this value is never used.
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, p. 1, below Eq. (1) and Eq. (4)

import Mathlib

/-!
# Von Neumann entropy (nats), pure states and the minimum output entropy

Hastings, *Superadditivity of communication capacity using entangled inputs*, arXiv:0809.3972v4,
p. 1, below Eq. (1) and Eq. (4) (PDF p. 1).

* `vnEntropy ρ = H(ρ) = −Tr ρ ln ρ`, with the natural logarithm and `0 ln 0 = 0`: for a Hermitian
  matrix, `∑ᵢ −pᵢ ln pᵢ` over its eigenvalues `pᵢ` (with multiplicity).
* `IsUnitVector ψ`: `∑ₐ |ψₐ|² = 1` (Euclidean norm, not the sup norm of `n → ℂ`).
* `pureState ψ = |ψ⟩⟨ψ|`, the matrix `(ψₐ ψ̄_b)ₐ_b`.
* `minOutputEntropy Φ = H^min(Φ) = min_{|ψ⟩} H(Φ(|ψ⟩⟨ψ|))`, the infimum over **all** unit vectors of
  the input space `ℂⁿ` (for a product input space `ℂ^{m × k}` entangled vectors included).
-/

noncomputable section

open scoped ComplexConjugate

namespace HastingsSuperadd

/-- `H(ρ) = −Tr(ρ ln ρ)` (natural logarithm, `0 ln 0 = 0`; arXiv:0809.3972v4, p. 1): the sum of
`−p ln p` over the eigenvalues `p` of the Hermitian matrix `ρ`.

**Formalization Note** It is only applied to outputs of channels on pure states, which are positive
semidefinite of trace one, hence Hermitian; on a non-Hermitian matrix the value `0` is a placeholder
that no statement uses. -/
def vnEntropy {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  if h : ρ.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

/-- `ψ` is a unit vector of `ℂⁿ` for the Euclidean norm: `∑ₐ |ψₐ|² = 1`. -/
def IsUnitVector {n : Type*} [Fintype n] (ψ : n → ℂ) : Prop :=
  ∑ a, ‖ψ a‖ ^ 2 = 1

/-- The pure state `|ψ⟩⟨ψ|`, with entries `ψₐ · conj(ψ_b)`. -/
def pureState {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- The minimum output entropy `H^min(Φ) = min_{|ψ⟩} H(Φ(|ψ⟩⟨ψ|))` (Eq. (4), arXiv:0809.3972v4,
p. 1), in nats: the infimum of `H(Φ(|ψ⟩⟨ψ|))` over all unit vectors `ψ` of the input space.

**Formalization Note** For a channel with nonempty finite input type the set is nonempty, bounded
below by `0`, and the infimum is attained (the unit sphere is compact and `ψ ↦ H(Φ(|ψ⟩⟨ψ|))` is
continuous), so it is the printed minimum. -/
def minOutputEntropy {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (Φ : Matrix n n ℂ → Matrix m m ℂ) : ℝ :=
  sInf ((fun ψ : n → ℂ => vnEntropy (Φ (pureState ψ))) '' {ψ | IsUnitVector ψ})

end HastingsSuperadd


