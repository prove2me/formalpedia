-- Prove2me | Definitions.hex_71.hex_30.Def_Chemotaxis_Paper3_IntervalDomainStrongRealizationConstruction
-- name    : Chemotaxis_Paper3_IntervalDomainStrongRealizationConstruction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:23.853019+00:00
-- url     : https://prove2.me/theorems/7130a86b-03cc-5aa1-8eae-8b50f8873b92
-- title:
--   Continuous extension of an interval perturbation
-- statement:
--   For a continuous profile $w$ on $[0,1]$, the definitions give a map $c$ from the real line to the interval and a representative $\widetilde w$ of the perturbation from $u_*$ by
--   $$
--   c(x)=\max\{0,\min\{x,1\}\},\qquad \widetilde w(x)=w(c(x))-u_*,\qquad x\in\mathbb R.
--   $$
--
--   This gives a globally continuous representative that agrees with the physical perturbation on $[0,1]$ and extends it by the corresponding endpoint value on each exterior half-line.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongRealizationConstruction.lean, lines 49-68, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
/-- Clamp a real coordinate into the unit interval, bundled as an interval
point. -/
def paper3ClampPoint (x : ℝ) : intervalDomainPoint :=
  ⟨max 0 (min x 1), le_max_left 0 _,
    max_le (by norm_num) (min_le_right x 1)⟩
/-- Globally continuous representative of the physical perturbation, obtained
by clamping to `[0,1]`. -/
def paper3ClampedPerturbationProfile
    (uStar : ℝ) (w : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  w (paper3ClampPoint x) - uStar
end
end Chemotaxis.Paper3
end


