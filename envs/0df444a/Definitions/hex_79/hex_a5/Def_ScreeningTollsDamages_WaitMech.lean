-- Prove2me | Definitions.hex_79.hex_a5.Def_ScreeningTollsDamages_WaitMech
-- name    : ScreeningTollsDamages_WaitMech
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:13.41479+00:00
-- url     : https://prove2.me/theorems/79a5f510-3a11-5682-af59-f763e9935283
-- title:
--   Stationary waitlists with free re-entry: option values, discounted tolls, reduced forms (23) and direct waitlist mechanisms
-- statement:
--   A waitlist option $(c, t, p)$ charges $c$ now, waits $t$ and delivers the good with probability $p$; after a failure the agent re-enters. With discount rate $\rho$ its value to a type with value $v$ is $V = \sum_{n \ge 0} ((1-p)e^{-\rho t})^n (-c + p e^{-\rho t} v)$ and the discounted toll stream is $\sum_{n \ge 0} ((1-p)e^{-\rho t})^n c$. Reduced form: $x = p e^{-\rho t}/(1 - (1-p)e^{-\rho t})$, $\tilde c = c/(1 - (1-p)e^{-\rho t})$ (23). A stationary direct waitlist mechanism gives every report a waitlist and an option $(c,t,p)$; options with $p = 0$ are the outside option. Feasibility: $c, t \ge 0$, $p \in [0,1]$, measurability, (IC), (IR) and the steady-state constraints (22); the objective counts utility and $\gamma$ times the tolls discounted back to initial entry at rate $\rho$. Its reduced form is the baseline mechanism $(\tilde c, x, y)$ with $y = \varnothing$ where $p = 0$.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Appendix B, pp. 36-38

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism

open MeasureTheory

namespace ScreeningTollsDamages

/-- The expected discounted utility `V(v; c, t, p)` of a type with value `v` for the good who
chooses the waitlist option `(c, t, p)` with free re-entry (arXiv:2508.04456v6, Appendix B,
pp. 36-37): attempt `n = 0, 1, 2, …` starts at date `n t` and is reached with probability
`(1 − p)ⁿ`; it costs the toll `c` at its start and delivers the good (value `v`) with probability
`p` at its end, everything discounted at rate `ρ`:
`V = Σₙ ((1 − p) e^{−ρt})ⁿ (−c + p e^{−ρt} v)`. -/
noncomputable def waitValue (ρ v c t p : ℝ) : ℝ :=
  ∑' n : ℕ, ((1 - p) * Real.exp (-ρ * t)) ^ n * (-c + p * Real.exp (-ρ * t) * v)

/-- The toll payments of the same agent discounted back to her initial entry date at rate `ρ`:
`Σₙ ((1 − p) e^{−ρt})ⁿ c` (p. 38). -/
noncomputable def waitToll (ρ c t p : ℝ) : ℝ :=
  ∑' n : ℕ, ((1 - p) * Real.exp (-ρ * t)) ^ n * c

/-- The reduced-form quality `x = p e^{−ρt} / (1 − (1 − p) e^{−ρt})` (equation (23), p. 37). -/
noncomputable def redX (ρ t p : ℝ) : ℝ :=
  p * Real.exp (-ρ * t) / (1 - (1 - p) * Real.exp (-ρ * t))

/-- The reduced-form toll `c̃ = c / (1 − (1 − p) e^{−ρt})` (equation (23), p. 37). -/
noncomputable def redC (ρ c t p : ℝ) : ℝ :=
  c / (1 - (1 - p) * Real.exp (-ρ * t))

/-- A **stationary direct waitlist mechanism** (Appendix B, pp. 36-37): every report gets a
waitlist `y ∈ {∅, A, B}` and an option `(c, t, p)` on it (toll, wait time, success probability). -/
structure WaitMech where
  /-- the toll `c` -/
  toll : ℝ × ℝ → ℝ
  /-- the wait time `t` -/
  wait : ℝ × ℝ → ℝ
  /-- the success probability `p` -/
  prob : ℝ × ℝ → ℝ
  /-- the waitlist `y` (`none` = outside option) -/
  good : ℝ × ℝ → Option Good

namespace WaitMech

/-- The expected discounted utility of type `p` from reporting `q`: `V_y(v; c, t, p)` on the
waitlist `y = y(q)` with the option of `q`; options with success probability `0` are the outside
option (utility `0`). -/
noncomputable def util (ρ : ℝ) (W : WaitMech) (p q : ℝ × ℝ) : ℝ :=
  match W.good q with
  | some g => if 0 < W.prob q then waitValue ρ (Mechanism.value p g) (W.toll q) (W.wait q) (W.prob q) else 0
  | none => 0

/-- The discounted toll payments of type `q` (`0` at the outside option). -/
noncomputable def paid (ρ : ℝ) (W : WaitMech) (q : ℝ × ℝ) : ℝ :=
  match W.good q with
  | some _ => if 0 < W.prob q then waitToll ρ (W.toll q) (W.wait q) (W.prob q) else 0
  | none => 0

/-- Type `q` chooses waitlist `g` (with a positive success probability). -/
def Chooses (W : WaitMech) (q : ℝ × ℝ) (g : Good) : Prop :=
  W.good q = some g ∧ 0 < W.prob q

/-- **Feasibility** of a stationary waitlist mechanism on `[0, 1]²` (pp. 36-38): `c ∈ ℝ₊`,
`t ∈ ℝ₊`, `p ∈ [0, 1]`, measurable rules, incentive compatibility, individual rationality and
the steady-state constraints (22): `∫ 1{(a, b) chooses A} dF ≤ s_A`,
`∫ 1{(a, b) chooses B} dF ≤ s_B`. -/
def Feasible (ρ : ℝ) (μ : Measure (ℝ × ℝ)) (sA sB : ℝ) (W : WaitMech) : Prop :=
  (∀ q ∈ typeSquare 1, 0 ≤ W.toll q ∧ 0 ≤ W.wait q ∧ 0 ≤ W.prob q ∧ W.prob q ≤ 1) ∧
    Measurable W.toll ∧ Measurable W.wait ∧ Measurable W.prob ∧
    MeasurableSet {q | W.good q = some Good.A} ∧ MeasurableSet {q | W.good q = some Good.B} ∧
    (∀ p ∈ typeSquare 1, ∀ q ∈ typeSquare 1, W.util ρ p q ≤ W.util ρ p p) ∧
    (∀ p ∈ typeSquare 1, 0 ≤ W.util ρ p p) ∧
    μ {q | q ∈ typeSquare 1 ∧ W.Chooses q Good.A} ≤ ENNReal.ofReal sA ∧
    μ {q | q ∈ typeSquare 1 ∧ W.Chooses q Good.B} ≤ ENNReal.ofReal sB

/-- The designer's objective for the waitlist mechanism, with toll payments discounted back to
the initial entry date at the agents' rate `ρ`: `∫ [V + γ·(discounted tolls)] dF`. -/
noncomputable def objective (ρ : ℝ) (μ : Measure (ℝ × ℝ)) (γ : ℝ) (W : WaitMech) : ℝ :=
  ∫ q, (W.util ρ q q + γ * W.paid ρ q) ∂μ

/-- The **reduced form** of a waitlist mechanism (p. 37): the baseline direct mechanism
`(c̃, x, y)` with `x = p e^{−ρt}/(1 − (1 − p) e^{−ρt})`, `c̃ = c/(1 − (1 − p) e^{−ρt})`, and
`y = ∅` where the success probability is `0`. -/
noncomputable def reduce (ρ : ℝ) (W : WaitMech) : Mechanism where
  toll q := redC ρ (W.toll q) (W.wait q) (W.prob q)
  qual q := redX ρ (W.wait q) (W.prob q)
  good q := if 0 < W.prob q then W.good q else none

end WaitMech

end ScreeningTollsDamages


