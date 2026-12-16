-- Prove2me | Definitions.hex_63.hex_58.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFourProfileResolver
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityFourProfileResolver
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:49:52.152883+00:00
-- url     : https://prove2.me/theorems/6358e811-8c30-5602-b7ff-2e45c774c696
-- title:
--   Four-profile differences for the elliptic source and signal
-- statement:
--   For four real-valued profiles $u_2,u_1,v_2,v_1$ on $\mathbb R$, let $\mathcal E$ denote the whole-line frozen elliptic resolver. The bundle defines the power-source difference, the resolved value difference, and the resolved gradient difference by
--   $$
--   \begin{aligned}
--   S(x)&=\bigl(u_2(x)^\gamma-u_1(x)^\gamma\bigr)-\bigl(v_2(x)^\gamma-v_1(x)^\gamma\bigr),\\
--   P(x)&=\bigl(\mathcal E u_2(x)-\mathcal E u_1(x)\bigr)-\bigl(\mathcal E v_2(x)-\mathcal E v_1(x)\bigr),\\
--   G(x)&=\bigl((\mathcal E u_2)'(x)-(\mathcal E u_1)'(x)\bigr)-\bigl((\mathcal E v_2)'(x)-(\mathcal E v_1)'(x)\bigr).
--   \end{aligned}
--   $$
--
--   The three objects record the same signed difference between two profile increments at the level of the elliptic source, the signal value, and the signal gradient.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFourProfileResolver.lean, lines 12-25, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
def fourProfilePowerSource (p : CMParams)
    (u₂ u₁ v₂ v₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u₂ x ^ p.γ - u₁ x ^ p.γ) -
    (v₂ x ^ p.γ - v₁ x ^ p.γ)
def fourProfileResolverValue (p : CMParams)
    (u₂ u₁ v₂ v₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (frozenElliptic p u₂ x - frozenElliptic p u₁ x) -
    (frozenElliptic p v₂ x - frozenElliptic p v₁ x)
def fourProfileResolverGradient (p : CMParams)
    (u₂ u₁ v₂ v₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv (frozenElliptic p u₂) x - deriv (frozenElliptic p u₁) x) -
    (deriv (frozenElliptic p v₂) x - deriv (frozenElliptic p v₁) x)
end Chemotaxis.Paper1
end
end


