-- Prove2me | Definitions.hex_be.hex_03.Def_StatDiscrimInfo_WithinEps
-- name    : StatDiscrimInfo_WithinEps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:57.662485+00:00
-- url     : https://prove2.me/theorems/be03c601-5979-557b-9acf-630e0679d25b
-- title:
--   Definition 3: within ε of full information
-- statement:
--   **Definition 3** (p. 24). Given $\varepsilon\ge0$, $\langle S,\pi\rangle$ is within $\varepsilon$ of full information if for each $s\in S$ there is $\theta_s\in\Theta$ with $\pi(s\mid\theta)\le\varepsilon\,\pi(s\mid\theta_s)$ for every $\theta\ne\theta_s$.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Definition 3, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_a2.hex_01.Def_StatDiscrimInfo_SignalStructure

namespace StatDiscrimInfo

/-- **Within `ε` of full information** (arXiv:2508.20053v3, Definition 3, p. 24): given `ε ⩾ 0`, a
signal structure `⟨S,π⟩` is within `ε` of full information if for each signal `s ∈ S` there is a
skill type `θ_s ∈ Θ` with `π(s|θ) ⩽ ε π(s|θ_s)` for every other skill type `θ ∈ Θ \ {θ_s}`. -/
def WithinEps {Θ : Type*} [Fintype Θ] {S : Type*} [Fintype S] (ε : ℝ)
    (σ : SignalStructure Θ S) : Prop :=
  ∀ s, ∃ θs : Θ, ∀ θ, θ ≠ θs → σ.π s θ ≤ ε * σ.π s θs

end StatDiscrimInfo


