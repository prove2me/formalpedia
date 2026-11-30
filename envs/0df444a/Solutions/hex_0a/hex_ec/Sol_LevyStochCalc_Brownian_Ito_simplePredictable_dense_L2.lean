-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.simplePredictable_dense_L2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:25:06.369149+00:00
-- url     : https://prove2.me/submissions/580fefbc-37a2-4221-b2b3-5947408e654f

import Definitions.hex_22.hex_eb.Def_SourceProof_1199f50b2446ab81aa9b8339

import Definitions.hex_29.hex_96.Def_LevyStochCalc_Brownian_ItoDensityPredictableL2_F000
import Definitions.hex_58.hex_a4.Def_LevyStochCalc_Brownian_ItoDensityPredictableL2_F001
import Definitions.hex_e8.hex_ac.Def_LevyStochCalc_Brownian_ItoDensityPredictableL2_F002
import Definitions.hex_1d.hex_92.Def_LevyStochCalc_Brownian_ItoDensityPredictableL2_F003

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Density of the simple predictable processes in `L²`

Removal of the boundedness restriction by truncation: the `eLpNorm`/`lintegral`
dictionary on the product measure, and the density results `simplePredictable_dense_L2`
and `adaptedSimple_dense_L2_brownian` for an arbitrary square-integrable integrand.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- maxHeartbeats: triangle-inequality lift through nested lintegrals + Tonelli.

-- maxHeartbeats: triangle-inequality lift through nested lintegrals + Tonelli.

set_option maxHeartbeats 1600000 in
-- maxHeartbeats: typechecker budget for proof-heavy goal below.

theorem _root_.solution     {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T)
    (H : Ω → ℝ → ℝ) (h_meas : Measurable (Function.uncurry H))
    (h_sq_int : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    ∃ Hn : ℕ → SimplePredictable Ω T,
      Filter.Tendsto
        (fun n => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
          (‖H ω s - (Hn n).eval s ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P)
        Filter.atTop (nhds 0) := by
  first
  | exact Prove2MeSourceProof.h_1199f50b2446ab81aa9b8339
  | apply Prove2MeSourceProof.h_1199f50b2446ab81aa9b8339 <;> assumption

