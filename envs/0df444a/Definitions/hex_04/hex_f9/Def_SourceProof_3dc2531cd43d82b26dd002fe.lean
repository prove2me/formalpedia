-- Prove2me | Definitions.hex_04.hex_f9.Def_SourceProof_3dc2531cd43d82b26dd002fe
-- name    : SourceProof_3dc2531cd43d82b26dd002fe
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T19:17:18.306329+00:00
-- url     : https://prove2.me/theorems/04f9ba8e-1534-4ccc-8363-ea5a9da26d5e
-- title:
--   StochLean source theorem: ProbabilityTheory.levyIntegrand_toReal_of_abs_lt_one
-- statement:
--   The real-valued conversion of the Lévy integrand $1\wedge x^2$ equals $x^2$ when $|x|<1$.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/InfinitelyDivisible/LevyMeasure.lean#L53-L55

import Definitions.hex_a6.hex_3d.Def_SourceProof_c3e069bf138852082f57b309

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Lévy measures on the real line

The primitive predicate contains exactly the zero-atom condition and finiteness of the truncated
second moment.  Sigma-finiteness is derived by a countable level-set exhaustion and is deliberately
not installed as a global instance.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

theorem _root_.Prove2MeSourceProof.h_3dc2531cd43d82b26dd002fe {x : ℝ} (hx : |x| < 1) :
    (levyIntegrand x).toReal = x ^ 2 := by
  rw [_root_.Prove2MeSourceProof.h_c3e069bf138852082f57b309 hx, ENNReal.toReal_ofReal (sq_nonneg x)]
namespace IsLevyMeasure

variable {ν : Measure ℝ}

end IsLevyMeasure

end ProbabilityTheory


