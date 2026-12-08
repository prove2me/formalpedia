-- Prove2me | Definitions.hex_9d.hex_c5.Def_PhiFourQSim_expect
-- name    : PhiFourQSim_expect
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:22.742485+00:00
-- url     : https://prove2.me/theorems/9dc578d6-31dc-5faa-ba8a-b50e5809827f
-- title:
--   Expectation value $\langle\psi|A|\psi\rangle = \operatorname{Re}\langle\psi, A\psi\rangle$
-- statement:
--   For a $\mathbb C$-linear operator $A$ on a complex inner-product space $K$ and a vector $\psi\in K$, the **expectation value** of $A$ in $\psi$ is $\langle\psi|A|\psi\rangle = \operatorname{Re}\langle \psi, A\psi\rangle$.
--
--   **Formalization Note** $K$ plays the role of a common invariant domain of the field operators inside the Hilbert space of wavefunctions $\psi(\phi_1,\dots,\phi_V)$ (Eq. (26)), for instance Schwartz functions. For symmetric (Hermitian) $A$ the inner product $\langle\psi, A\psi\rangle$ is real, so the real part loses nothing; the mission applies this only to symmetric operators. Normalization $\|\psi\|=1$ is a hypothesis of the theorems.
-- source:
--   arXiv:1111.3633v2, Eq. (26), p. 22; pp. 24-26

import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **Expectation value** `⟨ψ|A|ψ⟩ := Re ⟪ψ, A ψ⟫` of an operator `A` in a state `ψ`
(arXiv:1111.3633v2, pp. 22-26; a state of the field is a normalized wavefunction, Eq. (26), p. 22).

**Formalization Note** `K` is a complex inner-product space playing the role of a common
invariant domain of the field operators inside the Hilbert space of wavefunctions (for instance
Schwartz functions on `ℝ^Ω` inside `L²(ℝ^Ω)`), and `A` is a `ℂ`-linear map `K → K`. For a
symmetric (Hermitian) `A`, `⟪ψ, A ψ⟫` is real, so taking the real part loses nothing; every use in
this mission applies `expect` to a symmetric operator. Normalization `‖ψ‖ = 1` is a hypothesis of
the theorems, not part of this definition. -/
noncomputable def expect {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : K →ₗ[ℂ] K) (ψ : K) : ℝ :=
  RCLike.re (inner ℂ ψ (A ψ))

end PhiFourQSim


