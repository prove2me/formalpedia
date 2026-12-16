-- Prove2me | Definitions.hex_6f.hex_d9.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuityNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuityNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:52.277545+00:00
-- url     : https://prove2.me/theorems/6fd9dba8-e252-573e-b127-a6829c9d5081
-- title:
--   Time clamping and whole-line $L^2$ realization of the physical forcing
-- statement:
--   For any target space and any $a,b\in\mathbb R$ with $a\le b$, the clamped version of a time-dependent family $f$ is defined by
--   $$
--   s\longmapsto f\bigl(\max\{a,\min\{s,b\}\}\bigr).
--   $$
--   The bundle also defines an $L^2(\mathbb R)$-valued trajectory on all real times by applying the closed-window realization to the exponentially weighted physical forcing of the population and signal in the frame moving at speed $c$, relative to the profiles $U$ and $V$.
--
--   The clamp retains the time argument inside the window and uses the corresponding endpoint outside it. The second definition places the windowed physical forcing in the whole-line Hilbert space.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingContinuityNatural.lean, lines 22-35, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
import Definitions.hex_55.hex_b0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveWindowForcing
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Clamp a time-dependent family to a fixed closed interval. -/
def positiveWindowClamp {E : Type*} {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → E) (s : ℝ) : E :=
  f (Set.projIcc a b hab s)
/-- The physical generator forcing, clamped in time to a closed positive
window and realized canonically in `L²(ℝ)`. -/
def weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) : ℝ → WholeLineRealL2 :=
  wholeLineRealL2PositiveWindowTrajectory hab
    (weightedGeneratorForcing p eta
      (coMovingPath c u) (coMovingPath c v) U V)
end Chemotaxis.Paper1
end
end


