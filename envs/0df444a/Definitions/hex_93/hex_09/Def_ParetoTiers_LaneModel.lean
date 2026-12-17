-- Prove2me | Definitions.hex_93.hex_09.Def_ParetoTiers_LaneModel
-- name    : ParetoTiers_LaneModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:06.116416+00:00
-- url     : https://prove2.me/theorems/9309727f-1e43-55d4-aa4a-9779c3aa363e
-- title:
--   The lane-pricing model (Sections 2.4 and 4.1)
-- statement:
--   $N$ lanes; a lane-load vector $m\in\Delta^{N-1}$ (nonnegative, summing to $1$) gives travel time $w(m_i)$ in lane $i$, where $w:[0,1]\to[\underline t,\bar t]$ is continuously differentiable, (strictly) increasing and convex with $0\le\underline t<\bar t<1$. It induces $F_m=\sum_i m_i\,\delta_{v(1-w(m_i))}$. The feasible set is $\{F: F\in\mathrm{MPC}(F_m)\text{ for some }m\}$ and laissez-faire is $Q_0=v(1-w(1/N))$.
--
--   **Formalization Note** Lanes are `Fin N`; $F_m$ is a sum of point masses with coefficients $m_i$ (equal qualities add). A mechanism using only deterministic lane assignments is the implementing mechanism of some $F_m$.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Example of Section 2.4 (p. 9) and Section 4.1 (p. 18)

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms

namespace ParetoTiers

/-!
# The lane-pricing model (Sections 2.4 and 4.1)

Kang and Dworczak, *Pareto-Improving Pricing: Why 3 Is Better Than 2*, arXiv:2609.22652v1,
Example of Section 2.4 (p. 9, PDF 10) and Section 4.1 (p. 18, PDF 19).

`N ≥ 2` lanes; a lane-load vector `m ∈ Δ^{N−1}` gives travel time `w(m_i)` in lane `i`, with
`w : [0,1] → [t_, t̄]` continuously differentiable, increasing and convex and `0 ≤ t_ < t̄ < 1`.
Travel time `t` is effective quality `v(1 − t)`, so `m` induces
`F_m = Σ_i m_i δ_{v(1 − w(m_i))}`. The feasible set is `⋃_m MPC(F_m)`, and the laissez-faire
benchmark is equal loads with quality `Q0 = v(1 − w(1/N))`.

**Formalization Note.**
* Lanes are `Fin N`; `m ∈ Δ^{N−1}` is `IsLaneLoad N m` (nonnegative entries summing to `1`).
* `w` is a function `ℝ → ℝ` with the stated properties on `[0,1]` (`LaneCongestion w tlo thi`,
  where `tlo, thi` are `t_, t̄`); "increasing" is strict (footnote 5). `v` satisfies the standing
  `IsQualityMap` (Section 2.1).
* `F_m` is the measure `Σ_i m_i • δ_{v(1 − w(m_i))}` (coefficients through `ENNReal.ofReal`; equal
  qualities in several lanes add up). A "mechanism using only deterministic lane assignments" is
  the implementing mechanism of some `F_m` itself (Proposition 1), not of an MPC of it.
* `laneFeasible` records the paper's feasible set `{F : F ∈ MPC(F_m) for some m}`; Proposition 1
  is stated for the deterministic `F_m` and the explicit laissez-faire `Q0 = laneQ0`.
-/

open MeasureTheory Set

/-- The congestion technology (p. 9, p. 18): `w : [0,1] → [t_, t̄]` continuously differentiable,
(strictly) increasing and convex, with `0 ≤ t_ < t̄ < 1`. -/
structure LaneCongestion (w : ℝ → ℝ) (tlo thi : ℝ) : Prop where
  tlo_nonneg : 0 ≤ tlo
  tlo_lt_thi : tlo < thi
  thi_lt_one : thi < 1
  maps_to : ∀ x ∈ Icc (0 : ℝ) 1, w x ∈ Icc tlo thi
  contDiff : ContDiffOn ℝ 1 w (Icc 0 1)
  strictMono : StrictMonoOn w (Icc 0 1)
  convex : ConvexOn ℝ (Icc 0 1) w

/-- A lane-load vector `m ∈ Δ^{N−1}`. -/
def IsLaneLoad (N : ℕ) (m : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1

/-- `F_m = Σ_i m_i δ_{v(1 − w(m_i))}` (p. 9). -/
noncomputable def laneDist (v w : ℝ → ℝ) (N : ℕ) (m : Fin N → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (m i) • Measure.dirac (v (1 - w (m i)))

/-- The feasible set `{F ∈ Δ([0,1]) : F ∈ MPC(F_m) for some m ∈ Δ^{N−1}}` (p. 9). -/
def laneFeasible (v w : ℝ → ℝ) (N : ℕ) : Set (Measure ℝ) :=
  {F | ∃ m : Fin N → ℝ, IsLaneLoad N m ∧ IsMPC F (laneDist v w N m)}

/-- The laissez-faire quality `Q0 = v(1 − w(1/N))` (p. 18). -/
noncomputable def laneQ0 (v w : ℝ → ℝ) (N : ℕ) : ℝ :=
  v (1 - w (1 / (N : ℝ)))

end ParetoTiers


