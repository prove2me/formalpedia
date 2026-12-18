-- Prove2me | Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
-- name    : SelDisclosure_IsReceiverUtility
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:08.499474+00:00
-- url     : https://prove2.me/theorems/0bfe4e33-3ce9-55b9-8355-31b3a793293b
-- title:
--   Receiver's utility: expected payoff differentiable and single-peaked at the posterior mean
-- statement:
--   The receiver's utility $u_r(a,\theta)$ satisfies the standing assumption: for every belief $\beta\in\Delta\Theta$ the expected payoff $a\mapsto\mathbb E_\beta[u_r(a,\theta)]$ is differentiable and single-peaked at $a_r(\beta)=\mathbb E_\beta[\theta]$.
--
--   **Formalization Note** Single-peaked: strictly increasing on $(-\infty,\mathbb E_\beta\theta]$ and strictly decreasing on $[\mathbb E_\beta\theta,\infty)$.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2, p. 4 (PDF 5), footnote 3

import Mathlib
import Definitions.hex_b9.hex_3f.Def_SelDisclosure_postMean

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The standing assumption on the receiver's utility `u_r(a, θ)` (Gao, arXiv:2204.07191v3,
Section 2, p. 4 (PDF 5), footnote 3): for every belief `β ∈ ΔΘ`, the expected payoff
`a ↦ E_β[u_r(a, θ)] = ∑_j β_j u_r(a, θ_j)` is differentiable and single-peaked at
`a_r(β) = E_β[θ]` (strictly increasing up to the peak and strictly decreasing after it). -/
def IsReceiverUtility (G : Game J D) (ur : ℝ → ℝ → ℝ) : Prop :=
  ∀ p : Fin J → ℝ, IsBeliefVec p →
    Differentiable ℝ (fun a => ∑ j, p j * ur a (G.θ j)) ∧
    StrictMonoOn (fun a => ∑ j, p j * ur a (G.θ j)) (Set.Iic (∑ j, p j * G.θ j)) ∧
    StrictAntiOn (fun a => ∑ j, p j * ur a (G.θ j)) (Set.Ici (∑ j, p j * G.θ j))

end SelDisclosure


