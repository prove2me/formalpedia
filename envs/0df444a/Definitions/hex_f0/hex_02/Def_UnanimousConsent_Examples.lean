-- Prove2me | Definitions.hex_f0.hex_02.Def_UnanimousConsent_Examples
-- name    : UnanimousConsent_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:52.740483+00:00
-- url     : https://prove2.me/theorems/f0023602-0de1-58ea-8382-05cfe762f914
-- title:
--   The environments of the Figure 1 example and of the Section 5.1 example, and the two-test menu of Section 5.1
-- statement:
--   **Uniform prior**: $G$ uniform on $[-1,1]$.
--
--   **Figure 1 example** (Section 3, p. 14). One agent type ($\lambda=0$; $v$ does not depend on it). In $E$: $u(\theta)=1+2\varepsilon$ for $\theta\ge0$ and $-1$ for $\theta<0$; $v(\theta,\lambda)=-1-\varepsilon$ for $\theta\ge0$ and $1$ for $\theta<0$. $\tilde E$ differs only by $\tilde u(\theta)=1-2\varepsilon$ for $\theta\in(1/2,1]$.
--
--   **Section 5.1 example** (p. 21). Types $\lambda_1=2/3$, $\lambda_2=1/3$ with probabilities $1-\varepsilon$, $\varepsilon$; $u(\theta)=\theta$, $v(\theta,\lambda)=\lambda-\theta$. The threshold test $t_1$ has proposal states $[0,1]$ and the interval test $t_2$ has $[1/12,7/12]$. The menu assigns $t_2$ to the report $1/3$ and $t_1$ to every other report, the principal proposing after the proposal signal.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 3 and Figure 1, pp. 14-15 (PDF 15-16); Section 5.1, p. 21 (PDF 22)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening

open MeasureTheory Set ProbabilityTheory

namespace UnanimousConsent

/-- The uniform distribution on `Θ = [−1, 1]` (density `1/2`), used in both examples. -/
noncomputable def uniformPrior : Measure ℝ := volume[|stateSpace]

/-- The environment `E` of the Figure 1 example (Section 3, p. 14), for a parameter `ε`: the state
is uniform on `[−1, 1]`; the agent has one type (written `λ = 0`; `v` does not depend on it);
`u(θ) = 1 + 2ε` for `θ ≥ 0` and `−1` for `θ < 0`; `v(θ, λ) = −1 − ε` for `θ ≥ 0` and `1` for
`θ < 0`. -/
noncomputable def fig1Env (ε : ℝ) : Env where
  G := uniformPrior
  Λ := {0}
  F := Measure.dirac 0
  u := fun θ => if 0 ≤ θ then 1 + 2 * ε else -1
  v := fun θ _ => if 0 ≤ θ then -1 - ε else 1

/-- The environment `Ẽ` of the Figure 1 example: as `E`, except that the principal's payoff is
reduced from `1 + 2ε` to `1 − 2ε` for `θ ∈ (1/2, 1]`. -/
noncomputable def fig1EnvTilde (ε : ℝ) : Env :=
  { fig1Env ε with
    u := fun θ => if 1 / 2 < θ then 1 - 2 * ε else if 0 ≤ θ then 1 + 2 * ε else -1 }

/-- The environment of the Section 5.1 example (p. 21), for a parameter `ε`: `θ` uniform on
`[−1, 1]`, two types `λ₁ = 2/3` and `λ₂ = 1/3` with probabilities `1 − ε` and `ε`, `u(θ) = θ`
and `v(θ, λ) = λ − θ`. -/
noncomputable def sec51Env (ε : ℝ) : Env where
  G := uniformPrior
  Λ := {1 / 3, 2 / 3}
  F := ENNReal.ofReal (1 - ε) • Measure.dirac (2 / 3) + ENNReal.ofReal ε • Measure.dirac (1 / 3)
  u := fun θ => θ
  v := fun θ l => l - θ

/-- The proposal states `[0, 1]` of the threshold test `t₁` of Section 5.1. -/
def sec51T1 : Set ℝ := Icc 0 1

/-- The proposal states `[1/12, 7/12]` of the interval test `t₂` of Section 5.1. -/
def sec51T2 : Set ℝ := Icc (1 / 12) (7 / 12)

/-- The two-test menu of Section 5.1 as a screening mechanism: the type `λ₂ = 1/3` is assigned
`t₂`, every other report (in particular `λ₁ = 2/3`) is assigned `t₁`; in each test the principal
proposes after the proposal signal. -/
noncomputable def sec51Menu : Mechanism where
  τ := fun l => if l = 1 / 3 then detTest uniformPrior sec51T2 else detTest uniformPrior sec51T1
  P := fun l => if l = 1 / 3 then {condPost uniformPrior sec51T2} else {condPost uniformPrior sec51T1}

end UnanimousConsent


