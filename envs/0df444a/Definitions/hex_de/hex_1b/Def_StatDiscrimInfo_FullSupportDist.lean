-- Prove2me | Definitions.hex_de.hex_1b.Def_StatDiscrimInfo_FullSupportDist
-- name    : StatDiscrimInfo_FullSupportDist
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:43.960485+00:00
-- url     : https://prove2.me/theorems/de1b12c7-cb92-56c9-addc-0d47682e4ab4
-- title:
--   Full-support distributions on the type space (Section 2, p. 7)
-- statement:
--   **Full-support distributions** (Section 2, p. 7). The true skill distribution $p\in\Delta(\Theta)$ and every perception $q\in\Delta(\Theta)$ have full support: $p(\theta)>0$ for all $\theta$ and $\sum_\theta p(\theta)=1$.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, p. 7 (PDF 7)

import Mathlib

namespace StatDiscrimInfo

/-- A **full-support distribution** on the finite type space `Θ` (arXiv:2508.20053v3, Section 2,
p. 7): the true skill distribution `p ∈ Δ(Θ)` and every perception `q ∈ Δ(Θ)` are assumed to have
full support ("For simplicity, we assume that both q and p have full support"). `prob θ` is the
probability of skill type `θ`. -/
structure FullSupportDist (Θ : Type*) [Fintype Θ] where
  /-- the probability mass function -/
  prob : Θ → ℝ
  /-- full support: every type has positive probability -/
  pos : ∀ θ, 0 < prob θ
  /-- total mass one -/
  sum_one : ∑ θ, prob θ = 1

end StatDiscrimInfo


