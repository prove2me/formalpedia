-- Prove2me | solution 1 for LeanNeuro.Emulation.ExactEmulation.indistinguishable_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:54:08.610906+00:00
-- url     : https://prove2.me/submissions/fe6d2526-9331-4997-9b44-aacd4f285828

/-
Copyright (c) 2026 Yasufumi Nakata.
SPDX-License-Identifier: Apache-2.0
Adapted from LeanNeuro/Emulation/Exact.lean at
aad22db00bf62187b5485c3b6ce523c950db1301.
-/
import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

set_option autoImplicit false

open LeanNeuro.Dynamics LeanNeuro.Emulation

universe u₁ u₃ v w

variable {SourceState : Type u₁} {TargetState : Type u₃}
variable {Input : Type v} {Output : Type w}
variable {source : DiscreteSystem SourceState Input Output}
variable {target : DiscreteSystem TargetState Input Output}

private theorem trace_encode_local (emulation : ExactEmulation source target)
    (initial : SourceState) (inputs : List Input) :
    target.trace (emulation.encode initial) inputs = source.trace initial inputs := by
  induction inputs generalizing initial with
  | nil => simp only [DiscreteSystem.trace, emulation.observe_commutes]
  | cons input inputs inductionHypothesis =>
      simp only [DiscreteSystem.trace, emulation.observe_commutes]
      rw [← emulation.step_commutes, inductionHypothesis]

theorem solution (emulation : ExactEmulation source target)
    (left right : SourceState) :
    target.Indistinguishable (emulation.encode left) (emulation.encode right) ↔
      source.Indistinguishable left right := by
  simp only [DiscreteSystem.Indistinguishable, trace_encode_local]
