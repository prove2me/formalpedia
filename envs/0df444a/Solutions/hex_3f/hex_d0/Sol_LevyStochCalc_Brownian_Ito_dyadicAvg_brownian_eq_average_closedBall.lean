-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.dyadicAvg_brownian_eq_average_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:29:16.872249+00:00
-- url     : https://prove2.me/submissions/a1080b2b-5b32-427b-bdfb-053e0f310cb3

import Definitions.hex_af.hex_9c.Def_SourceProof_fb9bb6c8d4545e37b51e590f

import Definitions.hex_88.hex_a5.Def_LevyStochCalc_Brownian_ItoDensityDyadicAverages_F000
import Definitions.hex_d8.hex_8a.Def_LevyStochCalc_Brownian_ItoDensityDyadicAverages_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Left-shifted dyadic averages and cell-average identities

The left-shifted dyadic cell averages, which on the interval `(t_{i-1}, t_i]` take the
average over the previous cell and are therefore adapted, the simple predictable process
they define, and the identification of a cell average with an average of the integrand
over a closed ball, through the dyadic index of a time `s ∈ (0, T]`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- `omit` the unused `[MeasurableSpace Ω]` section variable.

-- `omit` the unused `[MeasurableSpace Ω]` section variable.

omit [MeasurableSpace Ω] in

theorem _root_.solution     {T : ℝ} (hT : 0 < T) (g : Ω → ℝ → ℝ) (n : ℕ) (i : Fin (2 ^ n)) (ω : Ω) :
    dyadicAvg_brownian (T := T) g n i ω =
      ⨍ y in Metric.closedBall
        ((dyadicPartition_brownian T n i.castSucc + dyadicPartition_brownian T n i.succ) / 2)
        ((dyadicPartition_brownian T n i.succ - dyadicPartition_brownian T n i.castSucc) / 2),
        g ω y ∂volume := by
  first
  | exact Prove2MeSourceProof.h_fb9bb6c8d4545e37b51e590f
  | apply Prove2MeSourceProof.h_fb9bb6c8d4545e37b51e590f <;> assumption

