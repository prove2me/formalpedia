-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.martingale_simpleIntegral_brownian
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:24:31.359625+00:00
-- url     : https://prove2.me/submissions/1677f926-203a-4a32-be93-9af33872694c

import Definitions.hex_ff.hex_56.Def_SourceProof_79c2c57f6aeff6dbd6853f31

import Definitions.hex_10.hex_b1.Def_LevyStochCalc_Brownian_ItoMartingale_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Martingale property of the simple Brownian integral

`simpleIntegral W H` is a martingale w.r.t. any filtration `ℱ` for which `W` is a
Brownian motion and `H` is adapted (`martingale_simpleIntegral_brownian`), via the
conditional-expectation identity for `W`. Builds on `Brownian/ItoSimple.lean` and
`Brownian/ItoDensity.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution     {P : Measure Ω} [IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsBrownianFiltration W ℱ)
    {T : ℝ} (H : SimplePredictable Ω T)
    (h_adapt : ∀ i : Fin H.N, @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ (H.partition i.castSucc)) (H.ξ i)) :
    MeasureTheory.Martingale (fun t : ℝ => simpleIntegral W H t)
      ℱ P := by
  first
  | exact Prove2MeSourceProof.h_79c2c57f6aeff6dbd6853f31
  | apply Prove2MeSourceProof.h_79c2c57f6aeff6dbd6853f31 <;> assumption

