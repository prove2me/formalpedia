-- Prove2me | Definitions.hex_77.hex_77.Def_SourceProof_4c96a642af2c2b9a1811dd30
-- name    : SourceProof_4c96a642af2c2b9a1811dd30
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T00:44:58.626132+00:00
-- url     : https://prove2.me/theorems/777731fd-0b91-4a9e-9652-d155e7a3fb7b
-- title:
--   StochLean source theorem: StochLean.positiveVariationStieltjes_measure_le
-- statement:
--   The positive variation Stieltjes measure is bounded above by the total variation Stieltjes measure.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Analysis/PathVariation/StieltjesIntegral.lean#L30-L33

import Definitions.hex_9a.hex_eb.Def_StochLean_Analysis_PathVariation_Stieltjes_F002
import Definitions.hex_42.hex_3f.Def_SourceProof_22908da40768e213d2860fb4
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Finite-horizon integration against a locally BV path

The increment integral on `(s,t]` is the difference of integrals against the
canonical positive and negative Stieltjes components. Integrability is measured
against their sum, the total-variation measure. The source integral from time
zero additionally contains `f 0 * x 0`; this is not a measure atom.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace StochLean

variable (x : ℝ≥0 → ℝ) (hx : LocallyBoundedVariationOn x univ)
  (hr : ∀ t, ContinuousWithinAt x (Ici t) t)

theorem _root_.Prove2MeSourceProof.h_4c96a642af2c2b9a1811dd30 :
    (positiveVariationStieltjes x hx hr).measure ≤ (totalVariationStieltjes x hx hr).measure := by
  rw [_root_.Prove2MeSourceProof.h_22908da40768e213d2860fb4]
  exact Measure.le_add_right le_rfl
variable {x hx hr} {f g : ℝ≥0 → ℝ} {s t : ℝ≥0}

end StochLean


