-- Prove2me | Definitions.hex_cd.hex_2a.Def_SourceProof_90c2d3be15ce60f9e46f9754
-- name    : SourceProof_90c2d3be15ce60f9e46f9754
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T18:47:03.375741+00:00
-- url     : https://prove2.me/theorems/cd2a04a4-7b1b-48bb-aec8-fd1b6cc44c1a
-- title:
--   StochLean source theorem: ProbabilityTheory.LevyTriplet.secondDifferenceMeasure_singleton_zero
-- statement:
--   The atom at zero of the Lévy second-difference measure equals the Gaussian variance times the squared frequency.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/InfinitelyDivisible/LevyKhintchine.lean#L699-L705

import Definitions.hex_8a.hex_03.Def_StochLean_Probability_InfinitelyDivisible_LevyKhintchine_F009
import Definitions.hex_18.hex_74.Def_SourceProof_e9384a57ef8c9b4459272f2a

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

namespace LevyTriplet

theorem _root_.Prove2MeSourceProof.h_90c2d3be15ce60f9e46f9754 (η : LevyTriplet) (s : ℝ) :
    secondDifferenceMeasure η s {0} =
      ENNReal.ofReal ((η.gaussianVariance : ℝ) * s ^ 2) := by
  simp only [ProbabilityTheory.LevyTriplet.secondDifferenceMeasure, Measure.add_apply, Measure.smul_apply,
    MeasurableSet.singleton, Measure.dirac_apply', Set.mem_singleton_iff, true_and,
    _root_.Prove2MeSourceProof.h_e9384a57ef8c9b4459272f2a, add_zero]
  simp
end LevyTriplet

namespace CompoundPoisson

end CompoundPoisson

namespace LevyTriplet

end LevyTriplet

end ProbabilityTheory


