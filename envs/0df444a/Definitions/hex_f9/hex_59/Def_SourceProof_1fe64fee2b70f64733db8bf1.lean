-- Prove2me | Definitions.hex_f9.hex_59.Def_SourceProof_1fe64fee2b70f64733db8bf1
-- name    : SourceProof_1fe64fee2b70f64733db8bf1
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T19:22:26.229827+00:00
-- url     : https://prove2.me/theorems/f9591a58-3fc4-55ff-b4ef-346f84359de0
-- title:
--   StochLean source theorem: ProbabilityTheory.NonnegativeLevyPair.gaussianLaw_zero_zero
-- statement:
--   The Gaussian law with zero mean and variance is the point mass at zero.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/InfinitelyDivisible/NonnegativeLevyKhintchine.lean#L156-L160

import Definitions.hex_0f.hex_6e.Def_StochLean_Probability_InfinitelyDivisible_LevySemigroup_F000
import Definitions.hex_d8.hex_53.Def_StochLean_Probability_InfinitelyDivisible_LevySemigroup_F001
import Definitions.hex_8a.hex_56.Def_StochLean_Probability_InfinitelyDivisible_LevySemigroup_F003
import Definitions.hex_5f.hex_57.Def_StochLean_Probability_InfinitelyDivisible_LevySemigroup_F004
import Definitions.hex_db.hex_ac.Def_StochLean_Probability_InfinitelyDivisible_Nonnegative_F000
import Definitions.hex_1d.hex_33.Def_StochLean_Probability_InfinitelyDivisible_Nonnegative_F001
import Definitions.hex_12.hex_80.Def_StochLean_Probability_InfinitelyDivisible_Nonnegative_F002
import Definitions.hex_1e.hex_a1.Def_SourceProof_3c9195c64e429293f81ae822
import Definitions.hex_8e.hex_b0.Def_SourceProof_538c4e6a97628af2c2729c15

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Nonnegative Levy--Khintchine parameters

The canonical parameters of a subordinator consist of a nonnegative deterministic part and a
positive jump measure integrating `min 1 x`.  This file embeds those parameters into StochLean's
fixed-truncation real Levy triplets and proves the constructive half of the nonnegative
Levy--Khintchine theorem, including nonnegative support of the resulting law.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

namespace NonnegativeLevyPair

theorem _root_.Prove2MeSourceProof.h_1fe64fee2b70f64733db8bf1 : LevyTriplet.gaussianLaw 0 0 =
    ProbabilityMeasure.pointMass 0 := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [_root_.Prove2MeSourceProof.h_3c9195c64e429293f81ae822, _root_.Prove2MeSourceProof.h_538c4e6a97628af2c2729c15,
    gaussianReal_zero_var]
end NonnegativeLevyPair
end ProbabilityTheory


