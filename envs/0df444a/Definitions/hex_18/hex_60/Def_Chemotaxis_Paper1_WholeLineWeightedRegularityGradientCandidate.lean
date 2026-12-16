-- Prove2me | Definitions.hex_18.hex_60.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientCandidate
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityGradientCandidate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:42:42.190114+00:00
-- url     : https://prove2.me/theorems/1860e669-0355-591b-81f1-085c52082aad
-- title:
--   Weighted Heat Gradient Candidate and Scalar Duhamel Histories
-- statement:
--   For real weight $\eta$, speed $c$, and base time $a$, let $Z_0\in L^2(\mathbb R;\mathbb R)$ and let $F$ be an $L^2(\mathbb R;\mathbb R)$-valued forcing. Writing $D_r^{(2)}$ for the weighted moving heat gradient on $L^2$, the full-generator gradient candidate is
--   $$
--   D_{t-a}^{(2)}Z_0+\int_a^t D_{t-q}^{(2)}F(q)\,dq.
--   $$
--   The time integral is a Bochner integral and the gradient operator is zero at zero lag. For a scalar forcing $f$, the same collection defines the value and gradient histories at time $r$ using the scalar weighted moving heat operator $S_\ell$ and its spatial-gradient counterpart $D_\ell$.
--   $$
--   \int_a^r [S_{r-q}f(q,\cdot)](x)\,dq,\qquad
--   \int_a^r [D_{r-q}f(q,\cdot)](x)\,dq.
--   $$
--
--   These definitions separate the initial-data and forcing contributions to the candidate spatial gradient and record the pointwise time integrals for the forced value and gradient.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGradientCandidate.lean, lines 22-90, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e1.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientL2
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- First spatial heat derivative of the full-generator mild candidate based
at `a`.  The totalized heat-gradient is zero at its zero-lag endpoint, which
is harmless in the Bochner time integral. -/
def weightedMovingHeatFullGradientCandidate
    (eta c a : ℝ) (Z₀ : WholeLineRealL2)
    (F : ℝ → WholeLineRealL2) (t : ℝ) : WholeLineRealL2 :=
  weightedMovingHeatL2Gradient eta c (t - a) Z₀ +
    ∫ q in a..t,
      weightedMovingHeatL2Gradient eta c (t - q) (F q)
/-- Scalar Duhamel history for the weighted moving heat flow. -/
def weightedMovingHeatValueHistory
    (eta c a r : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ q in a..r, weightedMovingHeatEta eta c (r - q) (f q) x
/-- Scalar spatial-gradient Duhamel history for the weighted moving heat
flow. -/
def weightedMovingHeatGradientHistory
    (eta c a r : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ q in a..r, weightedMovingHeatGradientEta eta c (r - q) (f q) x
end Chemotaxis.Paper1
end
end


