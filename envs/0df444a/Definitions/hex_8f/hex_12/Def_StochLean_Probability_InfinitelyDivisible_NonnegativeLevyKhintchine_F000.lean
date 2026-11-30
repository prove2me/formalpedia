-- Prove2me | Definitions.hex_8f.hex_12.Def_StochLean_Probability_InfinitelyDivisible_NonnegativeLevyKhintchine_F000
-- name    : StochLean_Probability_InfinitelyDivisible_NonnegativeLevyKhintchine_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T19:21:33.895658+00:00
-- url     : https://prove2.me/theorems/8f12aa65-67d9-53e2-9d38-5d57b624ab6b
-- title:
--   StochLean: Probability.InfinitelyDivisible.NonnegativeLevyKhintchine F000
-- statement:
--   Defines a nonnegative Lévy pair consisting of a nonnegative deterministic component and a jump measure supported on strictly positive values with integrable minimum of one and the jump size.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/InfinitelyDivisible/NonnegativeLevyKhintchine.lean#L27-L31

import Definitions.hex_0f.hex_6e.Def_StochLean_Probability_InfinitelyDivisible_LevySemigroup_F000
import Definitions.hex_d8.hex_53.Def_StochLean_Probability_InfinitelyDivisible_LevySemigroup_F001
import Definitions.hex_8a.hex_56.Def_StochLean_Probability_InfinitelyDivisible_LevySemigroup_F003
import Definitions.hex_5f.hex_57.Def_StochLean_Probability_InfinitelyDivisible_LevySemigroup_F004
import Definitions.hex_db.hex_ac.Def_StochLean_Probability_InfinitelyDivisible_Nonnegative_F000
import Definitions.hex_1d.hex_33.Def_StochLean_Probability_InfinitelyDivisible_Nonnegative_F001
import Definitions.hex_12.hex_80.Def_StochLean_Probability_InfinitelyDivisible_Nonnegative_F002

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

structure NonnegativeLevyPair where
  deterministicPart : NNReal
  jumpMeasure : Measure ℝ
  supportedPositive : ∀ᵐ x ∂jumpMeasure, 0 < x
  integrable_min_one : Integrable (fun x : ℝ ↦ min 1 x) jumpMeasure
namespace NonnegativeLevyPair

end NonnegativeLevyPair
end ProbabilityTheory


