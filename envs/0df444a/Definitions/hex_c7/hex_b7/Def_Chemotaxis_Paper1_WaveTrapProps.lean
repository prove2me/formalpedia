-- Prove2me | Definitions.hex_c7.hex_b7.Def_Chemotaxis_Paper1_WaveTrapProps
-- name    : Chemotaxis_Paper1_WaveTrapProps
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:49:44.608998+00:00
-- url     : https://prove2.me/theorems/c7b71b4b-89b5-53ee-8346-7b4e6699bf19
-- title:
--   Nontriviality and endpoint conditions for stationary wave profiles
-- statement:
--   A profile $U$ on $\mathbb R$ is nontrivial in the stated sense if $U(x)>0$ at some $x\in\mathbb R$. For a profile $W$, define its two-dimensional Cauchy jet and the corresponding derivative vector by $J_W=(W,W')$ and $J_W'=(W',W'')$. The profilewise linear Grönwall condition requires that at every $x_0$ with $U(x_0)=U'(x_0)=0$, for each $y\ge x_0$ there exist $K\in\mathbb R$ such that
--   $$\|J_U'(x)\|\le K\|J_U(x)\|\qquad\text{for every }x\in[x_0,y).$$
--   It also requires that for each $y\le x_0$ there exist $K\in\mathbb R$ such that the same inequality holds with $U$ replaced by $W(t)=U(-t)$ for every $x\in[-x_0,-y)$. Writing $V_U$ for the frozen elliptic field of $U$ and $m$ for the chemotactic exponent, left flatness means
--   $$U''(x)\to0,\qquad U'(x)\to0,\qquad \frac{d}{dx}\bigl(U(x)^m V_U'(x)\bigr)\to0\qquad\text{as }x\to-\infty.$$
--
--   Nontriviality excludes the zero profile in a positivity argument. The jet inequalities supply the two directions of control from a zero Cauchy jet, and left flatness specifies the derivative terms that vanish at the left end of the line.
-- source:
--   Chemotaxis/Paper1/WaveTrapProps.lean, lines 33-745, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set MeasureTheory
namespace Chemotaxis.Paper1
/-- Non-triviality of a nonnegative wave profile: positive somewhere.

This is the non-vacuous pin needed before applying the strong maximum
principle.  The zero profile does not satisfy it, while a positive decaying
traveling wave does. -/
def ProfileNontrivial (U : ℝ → ℝ) : Prop :=
  ∃ x : ℝ, 0 < U x
/-- The two-dimensional Cauchy jet `(U,U')` used for the direct
strong-maximum-principle route. -/
abbrev StationaryJet : Type := Fin 2 → ℝ
noncomputable def stationaryJet (U : ℝ → ℝ) (x : ℝ) : StationaryJet :=
  ![U x, deriv U x]
noncomputable def stationaryJetDeriv (U : ℝ → ℝ) (x : ℝ) : StationaryJet :=
  ![deriv U x, deriv (deriv U) x]
/-- Profile-wise version of the linear Grönwall payload. -/
def StationaryLinearGronwallProfileData (U : ℝ → ℝ) : Prop :=
  ∀ x₀, U x₀ = 0 → deriv U x₀ = 0 →
    (∀ y, x₀ ≤ y →
      ∃ K : ℝ, ∀ x ∈ Ico x₀ y,
        ‖stationaryJetDeriv U x‖ ≤ K * ‖stationaryJet U x‖) ∧
    (∀ y, y ≤ x₀ →
      ∃ K : ℝ, ∀ x ∈ Ico (-x₀) (-y),
        ‖stationaryJetDeriv (fun t => U (-t)) x‖ ≤
          K * ‖stationaryJet (fun t => U (-t)) x‖)
/-- Flatness of a stationary frozen profile at the left endpoint: the two
linear derivative terms and the chemotactic flux derivative vanish at `-∞`. -/
def FrozenStationaryFlatAtLeft (p : CMParams) (U : ℝ → ℝ) : Prop :=
  Tendsto (fun x => iteratedDeriv 2 U x) atBot (𝓝 0) ∧
    Tendsto (fun x => deriv U x) atBot (𝓝 0) ∧
      Tendsto
        (fun x => deriv
          (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
        atBot (𝓝 0)
end Chemotaxis.Paper1
end


