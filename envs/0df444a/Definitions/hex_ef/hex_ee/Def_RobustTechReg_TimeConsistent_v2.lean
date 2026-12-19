-- Prove2me | Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
-- name    : RobustTechReg_TimeConsistent_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T17:48:03.650881+00:00
-- url     : https://prove2.me/theorems/efee8625-457a-5a7b-aea5-7a873cebde02
-- title:
--   Time-consistency with well-posed deviations
-- statement:
--   **Well-posed continuation problems** (`ContWellPosed`). For a mechanism $\varphi$: for every $(\mathcal F,U)\in\mathfrak F\times\mathcal U$ and every $\mathcal G$-stopping level $h$, the continuation problem $\sup_{s\ge h}E[U_\varphi(\mu_s,s)]$ over $\mathcal F$-stopping levels $s\ge h$ has a largest solution.
--
--   **Time-consistency, second version** (`TimeConsistent_v2`, §3.3, pp. 24–25). $\varphi$ is time-consistent if for every $\mathcal G$-stopping level $h$: (i) no admissible $\varphi'$ conditionally dominates $\varphi$ on the stopping event $\{\ell^*=h\}$, and (ii) no admissible $\varphi'$ conditionally dominates $\varphi$ on the continuation event $\{\ell^*>h\}$. Here $\varphi'$ is admissible if it belongs to $\Phi$ in the sense of `InPhi_v2` (conditions (i)–(iii) of §2.4, progressive measurability, existence of the largest solution of (O)) and its continuation problems are well posed.
--
--   **Formalization Note.** This replaces `TimeConsistent` of `Def_RobustTechReg_TimeConsistent`; conditional dominance, the stopping and continuation events and the agent's continuation response are reused unchanged. In the first version a deviation $\varphi'$ could have a continuation problem with no largest solution, in which case the agent's response was set to $h$ by convention; a deviation could then "force" the agent to stop at $h$ and conditionally dominate any mechanism. For admissible deviations the convention is never used.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, §3.3, pp. 24–25

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- **Well-posedness of the continuation problems** under the mechanism `φ` (§3.3, p. 24): for
every `(F, U) ∈ 𝓕 × 𝓤` and every `G`-stopping level `h`, the continuation problem
`sup_{s ≥ h} E[U_φ(µ_s, s)]` has a largest solution. For such `φ` the fallback value in
`contLStar` is never used. -/
def ContWellPosed (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ∀ F : Learning S, ∀ u ∈ AgentPrefs M.v, ∀ h, IsStopLevel S.G h →
    ∃ ℓ, IsContLStar S F u φ h ℓ

/-- **Time-consistency**, second version (§3.3, pp. 24–25): for each `G`-stopping level `ℓ`,
(i) *Stopping*: there is no `φ' ∈ Φ` that conditionally dominates `φ` on `{ℓ* = ℓ}`;
(ii) *Continuing*: there is no `φ' ∈ Φ` that conditionally dominates `φ` on `{ℓ* > ℓ}`.

The deviations `φ'` range over the mechanisms of `Φ` in the sense of `InPhi_v2` whose
continuation problems are well posed (`ContWellPosed`), so that the agent's response
`ℓ'` to a deviation is always the largest solution of the continuation problem. -/
def TimeConsistent_v2 (S : Setting M L) (φ : L.Lvl → Ω → EReal) : Prop :=
  ∀ h, IsStopLevel S.G h →
    (¬ ∃ φ', InPhi_v2 S φ' ∧ ContWellPosed S φ' ∧ CondDom S φ φ' h (stopEvent S φ h)) ∧
      (¬ ∃ φ', InPhi_v2 S φ' ∧ ContWellPosed S φ' ∧ CondDom S φ φ' h (contEvent S φ h))

end RobustTechReg


