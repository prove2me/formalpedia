-- Prove2me | solution 1 for IsCadlag.leftJumpSet_eq_discontinuitySet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:25:32.578535+00:00
-- url     : https://prove2.me/submissions/2e1d085e-2356-4ef6-8223-b5ad7c21a551

import Theorems.hex_c0.hex_d3.Thm_IsCadlag_tendsto_nhdsLT_leftLim
import Theorems.hex_fa.hex_6c.Thm_IsCaglad_tendsto_nhdsGT_rightLim
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]


theorem solution [LinearOrder ι] [OrderTopology ι]
    [TopologicalSpace E] [T2Space E] {f : ι → E} (hf : IsCadlag f) :
    leftJumpSet f = {t | ¬ ContinuousAt f t} := by
  ext t
  refine ⟨fun h hc => h (hc.continuousWithinAt.leftLim_eq), fun hc h => hc ?_⟩
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, hf.isRightContinuous t⟩
  simpa [ContinuousWithinAt, h] using tendsto_leftLim_of_tendsto (hf.tendsto_nhdsLT t)
