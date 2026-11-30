-- Prove2me | Definitions.hex_6e.hex_4c.Def_EthierKurtz_feedbackClock
-- name    : EthierKurtz_feedbackClock
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T11:37:35.684656+00:00
-- url     : https://prove2.me/theorems/6e4c8dea-c5c6-49ff-bc72-23edfab05d99
-- title:
--   Absorbed clock solving $\sigma^\prime=x_0+\beta(\sigma)$
-- statement:
--   Let $x_0\in\mathbb R$ and let $\beta:[0,\infty)\to\mathbb R$. The clock $\sigma=\sigma_{x_0,\beta}$ is the solution of
--
--   $$
--   \sigma^\prime(t)=x_0+\beta(\sigma(t)),\qquad \sigma(0)=0,
--   $$
--
--   absorbed at the first zero $u^*$ of $x_0+\beta$. It is defined explicitly by
--
--   $$
--   \sigma(t)=\sup\Big\{u\ge 0:\ x_0+\beta(v)>0 \text{ for all } v\le u,\ \int_0^u\frac{dv}{x_0+\beta(v)}\le t\Big\}.
--   $$
--
--   Before absorption, $\sigma$ is the inverse of $u\mapsto\int_0^u dv/(x_0+\beta(v))$, and after the integral up to $u^*$ has been used up, $\sigma\equiv u^*$. The empty supremum is $0$; if one of the level sets is unbounded (the clock would reach infinity in finite time) the clock is defined to be identically $0$.
--
--   With $\beta$ a Brownian path, $t\mapsto x_0+\beta(\sigma(t))$ is the time-changed (Lamperti-type) representation of a Feller-type diffusion with generator $\tfrac12 a\,x f^{\prime\prime}$, absorbed at $0$; this is how the slow mode of a critical two-type branching process is realized in the limit.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Ch. 9 §2 Thm 2.1 (pp. 392–393); random-time-change representation of Markov chains in Z^d as in Ch. 6 §4 (Kurtz representation X(t)=X(0)+Σ_l l·Y_l(∫β_l(X))). https://doi.org/10.1002/9780470316658

import Mathlib

set_option autoImplicit true

open MeasureTheory Filter
open scoped NNReal Topology

namespace EthierKurtz

open Classical in
/-- The clock `σ` solving `σ'(t) = x₀ + β(σ(t))`, `σ(0) = 0`, absorbed at the first zero of
`x₀ + β`: `σ(t)` is the supremum of the levels `u` such that `x₀ + β > 0` on `[0, u]` and
`∫₀ᵘ dv / (x₀ + β(v)) ≤ t`. If one of these level sets is unbounded (the clock would explode in
finite time), the clock is defined to be identically `0`. -/
noncomputable def feedbackClock (x₀ : ℝ) (β : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  if ∀ s : ℝ≥0, BddAbove {u : ℝ≥0 | (∀ v ≤ u, 0 < x₀ + β v) ∧
      ∫ v in (0 : ℝ)..(u : ℝ), (x₀ + β v.toNNReal)⁻¹ ≤ (s : ℝ)} then
    sSup {u : ℝ≥0 | (∀ v ≤ u, 0 < x₀ + β v) ∧
      ∫ v in (0 : ℝ)..(u : ℝ), (x₀ + β v.toNNReal)⁻¹ ≤ (t : ℝ)}
  else 0

end EthierKurtz


