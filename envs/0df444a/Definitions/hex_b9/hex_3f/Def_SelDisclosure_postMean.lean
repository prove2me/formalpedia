-- Prove2me | Definitions.hex_b9.hex_3f.Def_SelDisclosure_postMean
-- name    : SelDisclosure_postMean
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:13.300196+00:00
-- url     : https://prove2.me/theorems/b93f4357-4575-54d9-80b3-41433df0b098
-- title:
--   Beliefs over states and the posterior mean E_{β(·|m)}[θ]
-- statement:
--   A belief is a probability vector over the $J$ states. Given a belief system $\beta$ (a belief $\beta(\cdot\mid m)$ for each message $m$), the posterior mean at $m$ is $\mathbb E_{\beta(\cdot\mid m)}[\theta]=\sum_j\beta(\theta_j\mid m)\theta_j$; it is the receiver's action and the sender's payoff (eq. (1)).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2, eqs. (1) and (3), pp. 4–6 (PDF 5–7)

import Mathlib
import Definitions.hex_68.hex_dd.Def_SelDisclosure_Game

namespace SelDisclosure

/-- A belief over the `J` states: a probability vector. -/
def IsBeliefVec {J : ℕ} (p : Fin J → ℝ) : Prop := (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

/-- The posterior mean `E_{β(·|m)}[θ] = ∑_j β(θ_j | m) θ_j` of a belief system
`β : X → Δ Θ` at the message `m` (Gao, arXiv:2204.07191v3, eqs. (1) and (3), pp. 4–6
(PDF 5–7)): it is the receiver's action and the sender's payoff. -/
def postMean {J : ℕ} {D : Type*} [Fintype D] {X : Type*} (G : Game J D)
    (β : X → Fin J → ℝ) (m : X) : ℝ :=
  ∑ j, β m j * G.θ j

end SelDisclosure


