-- Prove2me | Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
-- name    : SelDisclosure_eqReceiverPayoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:38.714648+00:00
-- url     : https://prove2.me/theorems/433ea7bc-23cd-5f66-b5d0-fc3904cfb5d3
-- title:
--   Receiver's ex-ante expected utility in an equilibrium
-- statement:
--   The receiver's ex-ante expected utility in an equilibrium $(\sigma,\beta)$: $\mathbb E[u_r(a(m),\theta)]$, where the type is drawn from the prior $q$, the message $m$ from $\sigma$, and the receiver plays its best response $a(m)=\mathbb E_{\beta(\cdot\mid m)}[\theta]$.
--
--   **Formalization Note** Written as the integral of $u_r(\mathbb E_{\beta(\cdot\mid m)}[\theta],\theta)$ against the joint law of (type, message). Posterior means lie in $[\theta_1,\theta_J]$ and $u_r(\cdot,\theta_j)$ is continuous under `IsReceiverUtility`, so the integrand is bounded and the integral is a genuine expectation.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 5, Proposition 9, p. 20 (PDF 21); Appendix C, p. 43 (PDF 44)

import Mathlib
import Definitions.hex_23.hex_6d.Def_SelDisclosure_IsPBE

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The receiver's ex-ante expected utility in an equilibrium `(σ, β)` (Gao,
arXiv:2204.07191v3, Section 5, Proposition 9, p. 20 (PDF 21), and Appendix C, p. 43 (PDF 44)):
`E[u_r(a(m), θ)]` where the type is drawn from the prior `q`, the message `m` from `σ`, and the
receiver plays its best response `a(m) = E_{β(·|m)}[θ]`. -/
noncomputable def eqReceiverPayoff (G : Game J D) (ur : ℝ → ℝ → ℝ)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) : ℝ :=
  ∫ p, ur (postMean G β p.2) (G.θ p.1.2) ∂(jointLaw G σ)

end SelDisclosure


