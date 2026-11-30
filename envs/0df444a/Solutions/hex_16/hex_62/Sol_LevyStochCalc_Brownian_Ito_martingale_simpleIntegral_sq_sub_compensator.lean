-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.martingale_simpleIntegral_sq_sub_compensator
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:21:39.667009+00:00
-- url     : https://prove2.me/submissions/ca1544af-a3c9-4d7e-8117-333a3065b2b6

import Definitions.hex_6b.hex_9e.Def_SourceProof_ad87eebc265310df7bf2d34e

import Definitions.hex_4f.hex_4b.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F000
import Definitions.hex_d9.hex_83.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F002
import Definitions.hex_cb.hex_5b.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F003

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian Itô integral: the compensated square of a simple integral

Weighted off-diagonal vanishing for products of Brownian increments, the clamped
expansion of the square of a difference of simple integrals, and the martingale
property of the compensated square
`(simpleIntegral W H t)² − ∫_{[0, t]} (H.eval u)² du` with respect to the
filtration `ℱ`.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution     {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsBrownianFiltration W ℱ)
    {T : ℝ} (hT : 0 < T) (G : SimplePredictable Ω T)
    (h_adapt : ∀ i : Fin G.N, @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ (G.partition i.castSucc)) (G.ξ i)) :
    MeasureTheory.Martingale
      (fun t ω => (simpleIntegral W G t ω) ^ 2
        - ∫ u in Set.Icc (0 : ℝ) t, (G.eval u ω) ^ 2 ∂volume)
      ℱ P := by
  first
  | exact Prove2MeSourceProof.h_ad87eebc265310df7bf2d34e
  | apply Prove2MeSourceProof.h_ad87eebc265310df7bf2d34e <;> assumption

