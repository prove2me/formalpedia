-- Prove2me | Definitions.hex_af.hex_2d.Def_StatDiscrimInfo_Decomposition
-- name    : StatDiscrimInfo_Decomposition
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:50.4622+00:00
-- url     : https://prove2.me/theorems/af2d9592-c214-552c-b26a-0fa89c7667a5
-- title:
--   Definition 1: the perception-correcting component C_A and the instrumental component I_A
-- statement:
--   **Definition 1** (p. 11). $C_A:=\sum_{s'}\mu_p(s')\sum_s\Big[1-\frac{\mu_p(s)/\mu_q(s)}{\mu_p(s')/\mu_q(s')}\Big]\sum_\theta q_{\langle S',\pi'\rangle}(\theta\mid s')g(s\mid s')\hat a_s(\theta)$ and $I_A:=\sum_{s'}\mu_p(s')\sum_\theta q_{\langle S',\pi'\rangle}(\theta\mid s')\big[\hat a'_{s'}(\theta)-\sum_s g(s\mid s')\hat a_s(\theta)\big]$.
--
--   **Formalization Note.** Of the two expressions the paper gives for each, $C_A$ is defined by the first and $I_A$ by the second; both use the posterior $q_{\langle S',\pi'\rangle}(\theta\mid s')$ and $g$ directly and so avoid $\mu_q(\theta\mid s,s')$, which is undefined where $g(s\mid s')=0$. The kernel $g$ and the selections $\hat a$, $\hat a'$ are explicit arguments; $A$ and $\langle S,\pi\rangle$ enter through $\hat a$.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Definition 1, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_c2.hex_00.Def_StatDiscrimInfo_JointSelections

namespace StatDiscrimInfo

variable {Θ : Type*} [Fintype Θ] {S S' : Type*} [Fintype S] [Fintype S']

/-- The **perception-correcting component** (arXiv:2508.20053v3, Definition 1, p. 11), first
expression:
`C_A(p, q, ⟨S,π⟩, ⟨S',π'⟩) := ∑_{s'} µ_p(s') ∑_s [1 − (µ_p(s)/µ_q(s)) / (µ_p(s')/µ_q(s'))]
  ∑_θ q_⟨S',π'⟩(θ|s') g(s|s') â_s(θ)`.

**Formalization Note.** `C_A` depends on the garbling kernel `g` and on the selection `â`
(footnotes 22-23); both are explicit arguments, and the firm `A` and `⟨S,π⟩` enter through `â`
(a selection for `A` at `⟨S,π⟩`). All denominators are positive when `g` is a garbling kernel
from `⟨S',π'⟩` to `⟨S,π⟩`, by full support and the positivity of every signal. -/
noncomputable def percCorr (p q : FullSupportDist Θ) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (â : S → Θ → ℝ) : ℝ :=
  ∑ s', muS' p σ' g s' * ∑ s,
    (1 - (muS p σ' g s / muS q σ' g s) / (muS' p σ' g s' / muS' q σ' g s')) *
      ∑ θ, posterior q σ' s' θ * g s s' * â s θ

/-- The **instrumental component** (Definition 1, p. 11), second expression:
`I_A(p, q, ⟨S,π⟩, ⟨S',π'⟩) := ∑_{s'} µ_p(s') ∑_θ q_⟨S',π'⟩(θ|s') [â'_{s'}(θ) − ∑_s g(s|s') â_s(θ)]`.

**Formalization Note.** `I_A` depends on `g`, `â` and `â'`, all explicit arguments. -/
noncomputable def instr (p q : FullSupportDist Θ) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (â : S → Θ → ℝ) (â' : S' → Θ → ℝ) : ℝ :=
  ∑ s', muS' p σ' g s' * ∑ θ, posterior q σ' s' θ * (â' s' θ - ∑ s, g s s' * â s θ)

end StatDiscrimInfo


