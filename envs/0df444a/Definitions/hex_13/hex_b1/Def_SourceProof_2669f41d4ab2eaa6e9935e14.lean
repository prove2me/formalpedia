-- Prove2me | Definitions.hex_13.hex_b1.Def_SourceProof_2669f41d4ab2eaa6e9935e14
-- name    : SourceProof_2669f41d4ab2eaa6e9935e14
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T18:29:54.101195+00:00
-- url     : https://prove2.me/theorems/13b129b7-7430-55e2-a3b6-d839acb010b8
-- title:
--   StochLean source theorem: ProbabilityTheory.LevyTriplet.continuous_exponent
-- statement:
--   The exponent associated with a Lévy triplet is continuous.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/InfinitelyDivisible/LevyKhintchine.lean#L519-L522

import Definitions.hex_19.hex_67.Def_StochLean_Probability_InfinitelyDivisible_LevyKhintchine_F006
import Definitions.hex_c1.hex_f6.Def_SourceProof_71a9e7e789f4050f49460788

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

theorem _root_.Prove2MeSourceProof.h_2669f41d4ab2eaa6e9935e14 (η : LevyTriplet) : Continuous η.exponent := by
  have hjump := (_root_.Prove2MeSourceProof.h_71a9e7e789f4050f49460788 η)
  unfold ProbabilityTheory.LevyTriplet.exponent
  fun_prop
end LevyTriplet

namespace CompoundPoisson

end CompoundPoisson

namespace LevyTriplet

end LevyTriplet

end ProbabilityTheory


