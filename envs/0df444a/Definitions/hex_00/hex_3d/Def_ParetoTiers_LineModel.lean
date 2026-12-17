-- Prove2me | Definitions.hex_00.hex_3d.Def_ParetoTiers_LineModel
-- name    : ParetoTiers_LineModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:54:51.859894+00:00
-- url     : https://prove2.me/theorems/003d347d-2e23-54da-9cfc-f49b845e8e71
-- title:
--   The waiting-line model (Section 4.2)
-- statement:
--   Arrival rate $\lambda>0$, capacity $\mu>0$, $\rho=\lambda/\mu\in(0,1)$. A deterministic line design $(K,m,s)$: $K\ge1$, $m,s\in\Delta^{K-1}$ with $m_i,s_i>0$ and line loads $\rho_i=\lambda m_i/(\mu s_i)=\rho m_i/s_i<1$. Waiting time $w(\rho_i)$ with $w:(0,1)\to[\underline t,\bar t]$ continuously differentiable, (strictly) increasing, convex, $0\le\underline t<\bar t<1$. The design induces $F_{(K,m,s)}=\sum_i m_i\,\delta_{v(1-w(\rho_i))}$; the feasible set is the union of their MPCs; laissez-faire is $K=1$, $Q_0=v(1-w(\rho))$.
--
--   **Formalization Note** Lines are `Fin K`; deterministic assignments to $K$ lines are the implementing mechanism of $F_{(K,m,s)}$.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Section 4.2, pp. 19–20

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms

namespace ParetoTiers

/-!
# The waiting-line model (Section 4.2)

Kang and Dworczak, *Pareto-Improving Pricing: Why 3 Is Better Than 2*, arXiv:2609.22652v1,
Section 4.2 (pp. 19–20, PDF 20–21).

Arrival rate `λ > 0`, total capacity `μ > 0`, load `ρ = λ/μ ∈ (0,1)`. A deterministic line design
`(K, m, s)` has `K ≥ 1` lines, routing shares `m ∈ Δ^{K−1}` and capacity shares `s ∈ Δ^{K−1}` with
`m_i, s_i > 0` and line loads `ρ_i = λ m_i / (μ s_i) = ρ m_i / s_i < 1`. Waiting time is `w(ρ_i)`
with `w : (0,1) → [t_, t̄]` continuously differentiable, increasing and convex, `0 ≤ t_ < t̄ < 1`.
The design induces `F_(K,m,s) = Σ_i m_i δ_{v(1 − w(ρ_i))}`; the feasible set is the union of the
MPCs of these, and laissez-faire is the single line, `Q0 = v(1 − w(ρ))`.

**Formalization Note.**
* Lines are `Fin K`; `IsLineDesign lam mu K m s` is the paper's restriction (`K ≥ 1`, positive
  shares summing to `1`, every line load `< 1`). The load is written `lam * m i / (mu * s i)`.
* `w` is a function `ℝ → ℝ` with the stated properties on the open interval `(0,1)`
  (`LineCongestion`), "increasing" strict (footnote 5); `v` satisfies the standing `IsQualityMap`.
* "Deterministic assignments to `k` lines" (Proposition 2) is the implementing mechanism of
  `F_(k,m,s)` itself. `lineFeasible` records the paper's feasible set.
-/

open MeasureTheory Set

/-- The congestion technology (p. 20): `w : (0,1) → [t_, t̄]` continuously differentiable,
(strictly) increasing and convex, with `0 ≤ t_ < t̄ < 1`. -/
structure LineCongestion (w : ℝ → ℝ) (tlo thi : ℝ) : Prop where
  tlo_nonneg : 0 ≤ tlo
  tlo_lt_thi : tlo < thi
  thi_lt_one : thi < 1
  maps_to : ∀ x ∈ Ioo (0 : ℝ) 1, w x ∈ Icc tlo thi
  contDiff : ContDiffOn ℝ 1 w (Ioo 0 1)
  strictMono : StrictMonoOn w (Ioo 0 1)
  convex : ConvexOn ℝ (Ioo 0 1) w

/-- The load `ρ_i = λ m_i / (μ s_i)` of a line with routing share `mi` and capacity share `si`. -/
noncomputable def lineLoad (lam mu mi si : ℝ) : ℝ :=
  lam * mi / (mu * si)

/-- A deterministic line design `(K, m, s)` (pp. 19–20): `K ≥ 1`, `m, s ∈ Δ^{K−1}` with positive
entries, every line load `< 1`. -/
def IsLineDesign (lam mu : ℝ) (K : ℕ) (m s : Fin K → ℝ) : Prop :=
  1 ≤ K ∧ (∀ i, 0 < m i) ∧ (∀ i, 0 < s i) ∧ ∑ i, m i = 1 ∧ ∑ i, s i = 1 ∧
    ∀ i, lineLoad lam mu (m i) (s i) < 1

/-- `F_(K,m,s) = Σ_i m_i δ_{v(1 − w(ρ_i))}` (p. 20). -/
noncomputable def lineDist (v w : ℝ → ℝ) (lam mu : ℝ) (K : ℕ) (m s : Fin K → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (m i) • Measure.dirac (v (1 - w (lineLoad lam mu (m i) (s i))))

/-- The feasible set: MPCs of the distributions of deterministic line designs (p. 20). -/
def lineFeasible (v w : ℝ → ℝ) (lam mu : ℝ) : Set (Measure ℝ) :=
  {F | ∃ (K : ℕ) (m s : Fin K → ℝ), IsLineDesign lam mu K m s ∧
    IsMPC F (lineDist v w lam mu K m s)}

/-- The laissez-faire quality `Q0 = v(1 − w(ρ))`, `ρ = λ/μ` (p. 20). -/
noncomputable def lineQ0 (v w : ℝ → ℝ) (lam mu : ℝ) : ℝ :=
  v (1 - w (lam / mu))

end ParetoTiers


