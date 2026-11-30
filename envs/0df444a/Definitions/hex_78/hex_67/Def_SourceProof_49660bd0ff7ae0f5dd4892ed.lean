-- Prove2me | Definitions.hex_78.hex_67.Def_SourceProof_49660bd0ff7ae0f5dd4892ed
-- name    : SourceProof_49660bd0ff7ae0f5dd4892ed
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T19:33:38.04012+00:00
-- url     : https://prove2.me/theorems/78676e3f-5614-44b9-a931-bd03f8e03184
-- title:
--   StochLean source theorem: ProbabilityTheory.SimplePredictableRep.memLp_integral_min_const
-- statement:
--   For a right-continuous martingale with square-integrable terminal value under the usual filtration hypotheses, the elementary integral of a uniformly bounded simple predictable representation against the capped martingale is square integrable.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Semimartingale/SimplePredictable/L2.lean#L92-L102

import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
import Definitions.hex_03.hex_eb.Def_StochLean_Probability_Process_Path_RightContinuous_F000
import Definitions.hex_63.hex_d3.Def_StochLean_Probability_Process_Semimartingale_SimplePredictable_Sampling_F000
import Definitions.hex_1c.hex_6e.Def_SourceProof_578bbe5ab7e6004e9a789433
import Definitions.hex_3f.hex_29.Def_SourceProof_7d58eb4e8ca0b9afe6bb32b4
import Definitions.hex_db.hex_62.Def_SourceProof_a9c44e06617a4753cffd0417
import Definitions.hex_db.hex_37.Def_SourceProof_ac7ce9a51c9b630bf39062ad
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # The source elementary-integral L2 estimate

For a martingale stopped at a finite deterministic horizon `T`, a uniform process bound `C`
on a simple predictable integrand gives `E[(H · X^T)^2] ≤ C^2 E[X_T^2]`. The source initial
term is retained, random endpoints are not bounded deterministically, and coefficients on
empty intervals are normalized before applying the discrete martingale estimate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsFiniteMeasure P] [SigmaFiniteFiltration P F]
  {X : ℝ≥0 → Ω → ℝ}

namespace SimplePredictableRep

theorem _root_.Prove2MeSourceProof.h_49660bd0ff7ae0f5dd4892ed (H : SimplePredictableRep F)
    (hX : Martingale X F P) (hF : F.IsUsual P) (hr : HasRightContinuousPaths X P)
    (T : ℝ≥0) (hXT : MemLp (X T) 2 P) (C : ℝ≥0)
    (hb : ∀ t ω, ‖H.toProcess t ω‖ ≤ C) :
    MemLp (H.integral (fun t ↦ X (min t T))) 2 P := by
  rw [← (_root_.Prove2MeSourceProof.h_ac7ce9a51c9b630bf39062ad H)]
  exact (_root_.Prove2MeSourceProof.h_578bbe5ab7e6004e9a789433 H.removeEmptyIntervals) hX hF hr T hXT C
    (fun ω ↦ by
      change ‖H.initial ω‖ ≤ (C : ℝ)
      simpa only [_root_.Prove2MeSourceProof.h_a9c44e06617a4753cffd0417] using hb 0 ω)
    ((_root_.Prove2MeSourceProof.h_7d58eb4e8ca0b9afe6bb32b4 H) C.coe_nonneg hb)
end SimplePredictableRep

namespace IsSimplePredictable

variable {H : ℝ≥0 → Ω → ℝ}

end IsSimplePredictable
end ProbabilityTheory


