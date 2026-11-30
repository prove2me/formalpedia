-- Prove2me | Definitions.hex_e3.hex_8b.Def_SourceProof_d11ad087607ea7f019708024
-- name    : SourceProof_d11ad087607ea7f019708024
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T20:27:52.128688+00:00
-- url     : https://prove2.me/theorems/e38b80a1-d5c8-4b88-b1d7-2acf0efa3418
-- title:
--   StochLean source theorem: ProbabilityTheory.IsSemimartingale.stochasticIntegral_indicator_integrator
-- statement:
--   Masking a semimartingale integrator by an initially measurable event gives a stochastic integral indistinguishable from the original integral masked by that event.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Semimartingale/StochasticIntegral/InitialMask.lean#L47-L57

import Definitions.hex_ae.hex_72.Def_StochLean_Probability_Process_Semimartingale_SimplePredictable_InitialMask_F000
import Definitions.hex_e7.hex_59.Def_SourceProof_34df0ff9749e9285f8ed730b
import Definitions.hex_9e.hex_a1.Def_SourceProof_470edda0db5866af621dc0b9
import Definitions.hex_50.hex_c2.Def_SourceProof_538276c71aeae59150be9f02
import Definitions.hex_13.hex_cb.Def_SourceProof_57e3872c06f0f302a693c481
import Definitions.hex_8f.hex_48.Def_SourceProof_6ecb08b0ecac59b7f0cdb61a
import Definitions.hex_26.hex_b9.Def_SourceProof_7e41a7708f0759111a0ce622
import Definitions.hex_9a.hex_22.Def_SourceProof_9f2f3563711c68b81e63664c
import Definitions.hex_01.hex_b3.Def_SourceProof_abb8e2f5680049693694a2fd
import Definitions.hex_ba.hex_3e.Def_SourceProof_ba15608e2ab7164b205d1611
import Definitions.hex_54.hex_f3.Def_SourceProof_e327ffe5c9d18f0324a2ad4e
import Definitions.hex_f9.hex_ea.Def_SourceProof_f5e68e551f95dbde3aa7e530

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Initial masks commute with the constructed stochastic integral

The source initial term is included in both identities. Combining the identities
with stopping gives the exact masked local-property convention.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ} {X H : ℝ≥0 → Ω → ℝ}

namespace IsSemimartingale
theorem _root_.Prove2MeSourceProof.h_d11ad087607ea7f019708024
    (hX : IsSemimartingale X F P) (hF : F.IsUsual P)
    (ha : Adapted F H) (hr : HasCagladPaths H P)
    {s : Set Ω} (hs : MeasurableSet[F 0] s) :
    Indistinguishable (((_root_.Prove2MeSourceProof.h_6ecb08b0ecac59b7f0cdb61a hX) hs).stochasticIntegral hF ha hr)
      (fun t ↦ s.indicator (hX.stochasticIntegral hF ha hr t)) P := by
  obtain ⟨S, hS, huS⟩ := _root_.Prove2MeSourceProof.h_abb8e2f5680049693694a2fd ha hF hr
  apply (_root_.Prove2MeSourceProof.h_34df0ff9749e9285f8ed730b ((_root_.Prove2MeSourceProof.h_6ecb08b0ecac59b7f0cdb61a hX) hs)) hF ha hr hS huS
  · simp only [_root_.Prove2MeSourceProof.h_57e3872c06f0f302a693c481]
    exact (_root_.Prove2MeSourceProof.h_538276c71aeae59150be9f02 ((_root_.Prove2MeSourceProof.h_e327ffe5c9d18f0324a2ad4e hX) hF ha hr hS huS)) s
  · exact (_root_.Prove2MeSourceProof.h_9f2f3563711c68b81e63664c ((_root_.Prove2MeSourceProof.h_7e41a7708f0759111a0ce622 ((_root_.Prove2MeSourceProof.h_470edda0db5866af621dc0b9 hX) hF ha hr)) s))
end IsSemimartingale

end ProbabilityTheory


