-- Prove2me | Definitions.hex_1a.hex_d6.Def_StochLean_Probability_InfinitelyDivisible_LevyKhintchine_F000
-- name    : StochLean_Probability_InfinitelyDivisible_LevyKhintchine_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T23:01:09.216026+00:00
-- url     : https://prove2.me/theorems/1ad669ab-877e-472f-a435-76549edf12a0
-- title:
--   StochLean: Probability.InfinitelyDivisible.LevyKhintchine F000
-- statement:
--   The fixed source truncation `x 1_{|x|<1}`.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/InfinitelyDivisible/LevyKhintchine.lean#L215-L216

import Definitions.hex_0e.hex_5f.Def_StochLean_Probability_InfinitelyDivisible_CompoundPoisson_F001
import Definitions.hex_1b.hex_41.Def_StochLean_Probability_InfinitelyDivisible_LevyMeasure_F001
import Definitions.hex_6f.hex_f3.Def_StochLean_Probability_InfinitelyDivisible_LevyMeasure_F002
import Definitions.hex_32.hex_d7.Def_StochLean_Probability_InfinitelyDivisible_LevyMeasure_F003
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Gaussian.Real

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Lévy triplets and the fixed truncation convention

This module fixes the data and truncation convention used by the real Lévy--Khintchine layer.  It
does not store an infinitely-divisible law or a representation theorem inside the triplet.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- The fixed source truncation `x 1_{|x|<1}`. -/
noncomputable def levyTruncation (x : ℝ) : ℝ := if |x| < 1 then x else 0
namespace LevyTriplet

end LevyTriplet

namespace CompoundPoisson

end CompoundPoisson

namespace LevyTriplet

end LevyTriplet

end ProbabilityTheory


