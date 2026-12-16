-- Prove2me | Definitions.hex_ec.hex_3b.Def_Chemotaxis_Paper1_WholeLineCauchyLongTimeFloor
-- name    : Chemotaxis_Paper1_WholeLineCauchyLongTimeFloor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:27:25.863543+00:00
-- url     : https://prove2.me/theorems/ec3b2c7d-bf54-5592-a231-25d9278ffc07
-- title:
--   Discrete samples of the exponential lower comparison profile
-- statement:
--   For real parameters $C$ and $\lambda$, let $L_{C,\lambda}$ denote the continuous-time exponential lower comparison profile. With $h$ the common time step determined by the model parameters and the bounded uniformly continuous initial profile on $\mathbb R$, the discrete profile is defined by
--   $$
--   L_{C,\lambda,n}=L_{C,\lambda}(nh),\qquad n\in\mathbb N.
--   $$
--
--   The definition specifies the lower comparison values at the times of the whole-line continuation steps.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyLongTimeFloor.lean, lines 643-646, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_75.hex_33.Def_Chemotaxis_Paper1_UniformTwoSidedConvergence
import Definitions.hex_fa.hex_3d.Def_Chemotaxis_Paper1_WholeLineCauchyCanonicalSegments
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
def wholeLineCauchyStepExpFloor
    (p : CMParams) (u₀ : WholeLineBUC) (C lam : ℝ) (n : ℕ) : ℝ :=
  wholeLineCauchyExpFloor C lam
    ((n : ℝ) * wholeLineCauchyGlobalStep p u₀)
end Chemotaxis.Paper1
end
end


