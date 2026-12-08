-- Prove2me | Definitions.hex_58.hex_2a.Def_PhiFourQSim_SatisfiesCCR
-- name    : PhiFourQSim_SatisfiesCCR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:23.573007+00:00
-- url     : https://prove2.me/theorems/582a4a84-d8d6-569a-94f3-5b5a2fe5bb23
-- title:
--   Canonical commutation relations $[\phi(x),\pi(y)] = i a^{-d}\delta_{x,y}\mathbb 1$, Eq. (2)
-- statement:
--   Field operators $\phi(x)$, $\pi(x)$, $x\in\Omega$, on a common domain $K$ satisfy the **canonical commutation relations** of the lattice field (Eq. (2), units $\hbar=c=1$) if for all sites $x,y$
--   $$\phi(x)\pi(y)-\pi(y)\phi(x) = i\,a^{-d}\,\delta_{x,y}\,\mathbb 1 .$$
--
--   **Formalization Note** The operators are $\mathbb C$-linear maps on a complex inner-product space $K$ (a common invariant domain); no bounded or finite-dimensional pair satisfies the relation, which is why matrices or bounded operators are not used. The propositions of the mission do not assume this relation, since their proofs never use it; the definition records the model of p. 5.
-- source:
--   arXiv:1111.3633v2, Eq. (2), p. 5

import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **Canonical commutation relations of the lattice field**, Eq. (2):
`[φ(x), π(y)] = i a^{-d} δ_{x,y} 1` for all sites `x, y`
(arXiv:1111.3633v2, Eq. (2), p. 5; units `ħ = c = 1`).

**Formalization Note** The field operators are `ℂ`-linear maps on a common invariant domain `K`
(a complex inner-product space); the relation is imposed on `K`. No bounded or finite-dimensional
pair satisfies (2), which is why the operators are not taken to be matrices or bounded operators.
The propositions of the mission do not assume (2) (their proofs never use it); this definition
records the model of p. 5. -/
def SatisfiesCCR {Ω K : Type*} [DecidableEq Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a : ℝ) (d : ℕ) (φ π : Ω → K →ₗ[ℂ] K) : Prop :=
  ∀ x y : Ω, φ x ∘ₗ π y - π y ∘ₗ φ x =
    if x = y then (Complex.I * ((a ^ d : ℝ)⁻¹ : ℂ)) • LinearMap.id else 0

end PhiFourQSim


