-- Prove2me | Definitions.hex_65.hex_2e.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalFloor
-- name    : Chemotaxis_Paper3_IntervalDomainMinimalSignalFloor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:29.413661+00:00
-- url     : https://prove2.me/theorems/652e82d3-4eab-5a61-82f3-ebae373544ea
-- title:
--   Lower power moment, signal floor, and eventual bounds
-- statement:
--   For prescribed mass $u_*$ and density upper bound $M$ on the unit interval, define a lower power moment $J$ and a signal floor $V$ by
--   $$
--   \begin{aligned}
--   J(u_*,M)&=\begin{cases}
--   u_*M^{\gamma-1} & \text{if }\gamma\le1,\\
--   u_*^\gamma & \text{if }\gamma>1,
--   \end{cases}\\
--   V(u_*,M)&=C_{\mathrm{res}}\nu J(u_*,M),
--   \end{aligned}
--   $$
--   where $C_{\mathrm{res}}$ is the unit interval resolvent mass lower bound constant. A separate condition requires positive bounds $\bar u$ and $v_{\mathrm{low}}$ such that every positive, globally bounded solution at the equilibrium mass eventually has $u\le\bar u$ and $v\ge v_{\mathrm{low}}$. A canonical pair selects such bounds when they exist and uses a default pair otherwise.
--
--   The moment supplies the mass contribution to the pointwise signal floor. The eventual bounds specify the orbit independent density ceiling and signal floor used in the two minimal model thresholds.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalSignalFloor.lean, lines 35-303, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_2d.hex_c1.Def_Chemotaxis_Paper3_IntervalDomainResolverMassGap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
noncomputable section
/-- The lower moment appearing in the paper's minimal persistence constant. -/
def intervalMinimalPowerMassLower
    (p : CM2Params) (uStar M : ℝ) : ℝ :=
  if p.γ ≤ 1 then uStar * M ^ (p.γ - 1) else uStar ^ p.γ
/-- The concrete pointwise signal floor determined by mass and an upper
bound. -/
def intervalMinimalSignalLower
    (p : CM2Params) (uStar M : ℝ) : ℝ :=
  unitIntervalResolverMassGapConstant p * p.ν *
    intervalMinimalPowerMassLower p uStar M
/-- The concrete orbit-independent upper/floor pair required by the two
minimal-model thresholds.  This is a proposition with a proved producer, not
an external constants package. -/
def IntervalDomainMinimalEventualBox
    (p : CM2Params) (uStar uBar vLower : ℝ) : Prop :=
  0 < uBar ∧ 0 < vLower ∧
    ∀ (u v : ℝ → intervalDomainPoint → ℝ),
      PositiveGlobalBoundedSolution intervalDomain p u v →
      HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
        (∀ᶠ t : ℝ in atTop, intervalDomain.supNorm (u t) ≤ uBar) ∧
        (∀ᶠ t : ℝ in atTop,
          ∀ x : intervalDomainPoint, vLower ≤ v t x)
/-- Canonical concrete constants: choose the proved eventual box when one
exists, and use a harmless default outside that parameter regime. -/
noncomputable def intervalDomainMinimalEventualBoxConstants
    (p : CM2Params) (uStar : ℝ) : ℝ × ℝ := by
  classical
  exact
    if h : ∃ c : ℝ × ℝ,
        IntervalDomainMinimalEventualBox p uStar c.1 c.2 then
      Classical.choose h
    else
      (1, 1)
end
end Chemotaxis.Paper3
end


