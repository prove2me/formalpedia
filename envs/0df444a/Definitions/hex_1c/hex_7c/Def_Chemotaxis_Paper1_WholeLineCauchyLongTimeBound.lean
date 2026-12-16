-- Prove2me | Definitions.hex_1c.hex_7c.Def_Chemotaxis_Paper1_WholeLineCauchyLongTimeBound
-- name    : Chemotaxis_Paper1_WholeLineCauchyLongTimeBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:27:13.900069+00:00
-- url     : https://prove2.me/theorems/1c7c59f4-cc5c-5983-9bbe-55fbcd724f91
-- title:
--   Exponential upper comparison profile and its discrete samples
-- statement:
--   For $C,t\in\mathbb R$, the continuous-time profile $U_C$ and its samples are defined by
--   $$
--   U_C(t)=1+(C-1)e^{-t},\qquad U_{C,n}=U_C(nh),\quad n\in\mathbb N.
--   $$
--   Here $h$ is the common time step determined by the model parameters and the bounded uniformly continuous initial profile on $\mathbb R$.
--
--   The definitions specify the continuous upper comparison profile relative to the equilibrium $1$ and its values at the times of the whole-line continuation steps.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyLongTimeBound.lean, lines 27-580, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fa.hex_3d.Def_Chemotaxis_Paper1_WholeLineCauchyCanonicalSegments
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
def wholeLineCauchyExpCeiling (C t : ℝ) : ℝ :=
  1 + (C - 1) * Real.exp (-t)
def wholeLineCauchyStepExpCeiling
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) : ℝ :=
  wholeLineCauchyExpCeiling C
    ((n : ℝ) * wholeLineCauchyGlobalStep p u₀)
end Chemotaxis.Paper1
end
end


