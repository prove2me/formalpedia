-- Prove2me | Definitions.hex_f0.hex_24.Def_PhiFourQSim_hamiltonian
-- name    : PhiFourQSim_hamiltonian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:57.438495+00:00
-- url     : https://prove2.me/theorems/f0244342-7b1a-5e00-9e34-e9a3caa0ad56
-- title:
--   Lattice $\phi^4$ Hamiltonian $H=\sum_x a^d[\tfrac12\pi(x)^2+\tfrac12(\nabla_a\phi)^2(x)+\tfrac12m_0^2\phi(x)^2+\tfrac{\lambda_0}{4!}\phi(x)^4]$, Eqs. (3), (15)
-- statement:
--   Let $\Omega$ be a finite lattice with spacing $a$ in $d$ spatial dimensions, $m_0^2,\lambda_0$ real bare parameters, $\phi(x),\pi(x)$ field operators on a common domain $K$, and $c$ a real finite-difference stencil. The **lattice $\phi^4$ Hamiltonian** is
--   $$H=\sum_{x\in\Omega}a^d\Big[\tfrac12\pi(x)^2+\tfrac12(\nabla_a\phi)^2(x)+\tfrac12m_0^2\phi(x)^2+\tfrac{\lambda_0}{4!}\phi(x)^4\Big].$$
--   The Hamiltonian $H(s)$ of Eq. (15) is this operator at the parameters $m_0^2(s),\lambda_0(s)$.
--
--   **Formalization Note** The last two terms are the on-site potential $U(x)$ of Eq. (53); the gradient term uses `PhiFourQSim.gradSq` with an arbitrary real stencil.
-- source:
--   arXiv:1111.3633v2, Eq. (3), p. 5; Eq. (15), p. 17

import Mathlib
import Definitions.hex_53.hex_2c.Def_PhiFourQSim_FiniteDifference
import Definitions.hex_d6.hex_cc.Def_PhiFourQSim_OnSitePotential

set_option autoImplicit false

namespace PhiFourQSim

/-- **Lattice φ⁴ Hamiltonian**, Eq. (15) (= Eq. (3) at parameters `m₀², λ₀`):
`H = Σ_{x∈Ω} a^d [½ π(x)² + ½ (∇_aφ)²(x) + ½ m₀² φ(x)² + (λ₀/4!) φ(x)⁴]`
(arXiv:1111.3633v2, Eq. (3), p. 5; Eq. (15), p. 17).

**Formalization Note** `Ω` is any finite type of sites, `a` the lattice spacing, `d` the number of
spatial dimensions, `m0sq` the real bare parameter `m₀²` (any sign), `lam0` the bare coupling;
`φ, π : Ω → (K →ₗ[ℂ] K)` are the field operators on a common invariant domain `K`, and `c` the
real finite-difference stencil of `gradComp`. The last two terms are `onSitePotential m0sq lam0 (φ x)`
(Eq. (53)). `H(s)` of Eq. (15) is this operator at the parameters `m₀²(s), λ₀(s)`. -/
noncomputable def hamiltonian {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (a : ℝ) (d : ℕ) (m0sq lam0 : ℝ) (φ π : Ω → K →ₗ[ℂ] K)
    (c : Ω → Fin d → Ω → ℝ) : K →ₗ[ℂ] K :=
  ∑ x, ((a ^ d : ℝ) : ℂ) •
    ((1 / 2 : ℂ) • π x ^ 2 + (1 / 2 : ℂ) • gradSq φ c x + onSitePotential m0sq lam0 (φ x))

end PhiFourQSim


