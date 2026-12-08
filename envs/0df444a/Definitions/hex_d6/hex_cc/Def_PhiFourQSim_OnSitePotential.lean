-- Prove2me | Definitions.hex_d6.hex_cc.Def_PhiFourQSim_OnSitePotential
-- name    : PhiFourQSim_OnSitePotential
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:24.950482+00:00
-- url     : https://prove2.me/theorems/d6ccf8ff-279a-5a33-9ef0-89f8bdcfae87
-- title:
--   On-site potential $U(x) = \tfrac{m_0^2}{2}\phi(x)^2 + \tfrac{\lambda_0}{4!}\phi(x)^4$ and its scalar form $u(y)$, Eq. (53)
-- statement:
--   For real parameters $m_0^2$ and $\lambda_0$, the scalar on-site potential is $u(y) = \frac{m_0^2}{2}y^2+\frac{\lambda_0}{4!}y^4$ for $y\in\mathbb R$, and the on-site potential operator built from a field operator $\phi(x)$ is $U(x) = \frac{m_0^2}{2}\phi(x)^2+\frac{\lambda_0}{4!}\phi(x)^4$ (Eq. (53)).
--
--   **Formalization Note** $m_0^2$ is the real parameter `m0sq`, which may be negative or zero; $4!=24$; operator powers are compositions of $\mathbb C$-linear maps.
-- source:
--   arXiv:1111.3633v2, Eq. (53), p. 26

import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **On-site potential, scalar form** `u(y) = (m₀²/2) y² + (λ₀/4!) y⁴` for a real field value `y`
(arXiv:1111.3633v2, Eq. (53), p. 26). Its least value over `y ∈ ℝ` is the `U_min` of Eq. (54).

**Formalization Note** `m0sq` is the real bare parameter `m₀²` (it may be `≤ 0`), not the square of
a real number; `4! = 24`. -/
noncomputable def onSitePoly (m0sq lam0 : ℝ) (y : ℝ) : ℝ :=
  m0sq / 2 * y ^ 2 + lam0 / 24 * y ^ 4

/-- **On-site potential operator** `U(x) = (m₀²/2) φ(x)² + (λ₀/4!) φ(x)⁴` built from the field
operator `φ(x)` (arXiv:1111.3633v2, Eq. (53), p. 26); powers are compositions of `ℂ`-linear maps
on the domain `K`. -/
noncomputable def onSitePotential {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (m0sq lam0 : ℝ) (φx : K →ₗ[ℂ] K) : K →ₗ[ℂ] K :=
  ((m0sq / 2 : ℝ) : ℂ) • φx ^ 2 + ((lam0 / 24 : ℝ) : ℂ) • φx ^ 4

end PhiFourQSim


