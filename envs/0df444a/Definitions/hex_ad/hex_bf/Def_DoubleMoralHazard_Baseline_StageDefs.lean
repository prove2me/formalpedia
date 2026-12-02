-- Prove2me | Definitions.hex_ad.hex_bf.Def_DoubleMoralHazard_Baseline_StageDefs
-- name    : DoubleMoralHazard_Baseline_StageDefs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T14:18:39.778701+00:00
-- url     : https://prove2.me/theorems/adbf5651-af05-553f-ab1f-4338d4fc7dda
-- title:
--   Stage window and no-payment promised utility (verification of Proposition 2)
-- statement:
--   Two auxiliary objects for the verification argument (proof of Proposition 2, via the HJB inequality of Appendix B.6).
--
--   1. **Stage window.** For a no-event termination time $\theta\in[0,\infty]$, the stage window is
--   $$S_\theta=\{t\in\mathbb R : 0\le t,\ t<\theta\}.$$
--   These are the times before the first observed event at which the agent is still employed.
--
--   2. **No-payment promised utility.** Let $J^u, J^o:\mathbb R\to\mathbb R$ be the agent's continuation values right after a $u$-event, respectively an $o$-event, at time $v$. The utility promised at time $t$ in the stage, counting only the post-event continuation values and ignoring payments made during the stage, is
--   $$W'(t)=\int_{S_\theta\cap[t,\infty)} e^{-(r+\mu)(v-t)}\,\mu\big(pJ^u(v)+(1-p)J^o(v)\big)\,dv.$$
--
--   Under full effort the first event arrives at rate $\mu$ and is a $u$-event with probability $p$. Discounting at rate $r$ and conditioning on survival gives the factor $e^{-(r+\mu)(v-t)}$. The true promised utility before the first event is at least $W'(t)$, because payments are nonnegative.
--
--   **Formalization Note.** $\theta$ is an extended nonnegative real (`ℝ≥0∞`), so that $\theta=\infty$ (no termination without an event) is allowed. Integrals are Bochner integrals with respect to Lebesgue measure.
-- source:
--   Dynamic Contract Design in the Presence of Double Moral Hazard (mission paper), Proposition 2 p. 20 and Appendix B.6 (HJB verification, (B.7)-(B.16)); auxiliary objects of the verification argument.

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set
open scoped ENNReal

/-- The stage window `[0, θ)`: the times before the first observed event at which the agent is
still employed, when the contract's no-event termination time is `θ`. -/
def stageSet (θ : ℝ≥0∞) : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < θ}

/-- The no-payment promised utility at time `t` of a stage ending at `θ` whose post-event
continuation values are `Ju` (`u`-event) and `Jo` (`o`-event), under full effort:
`W'(t) = ∫_{[t,θ)} e^{-(r+µ)(v-t)} µ (p Ju(v) + (1-p) Jo(v)) dv`. -/
noncomputable def Wnp (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v in stageSet θ ∩ Ici t,
    Real.exp (-((P.r + P.mu) * (v - t))) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v))

end DoubleMoralHazard.Baseline


