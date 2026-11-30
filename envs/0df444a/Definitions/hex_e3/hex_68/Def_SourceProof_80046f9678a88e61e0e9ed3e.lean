-- Prove2me | Definitions.hex_e3.hex_68.Def_SourceProof_80046f9678a88e61e0e9ed3e
-- name    : SourceProof_80046f9678a88e61e0e9ed3e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:44:29.397997+00:00
-- url     : https://prove2.me/theorems/e368f170-7fbe-4cb3-b8e5-2514fefc637e
-- title:
--   Source proof: is Stopping Time
-- statement:
--   This module preserves the source proof of is Stopping Time in the Predictable Time development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L43-L58

import Definitions.hex_0f.hex_5a.Def_BrownianMotion_StochasticIntegral_PredictableTime_F000
import Definitions.hex_3c.hex_8b.Def_SourceProof_37eb779c7772170138086451

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

@[expose] public section

open ProbabilityTheory ENNReal Filter
open scoped Topology

namespace MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}

section Preorder

variable [Preorder ι] {𝓕 : Filtration ι mΩ}

variable [OrderBot ι]

namespace IsPredictableTime

theorem _root_.Prove2MeSourceProof.h_80046f9678a88e61e0e9ed3e (hτ : IsPredictableTime 𝓕 τ) :
    IsStoppingTime 𝓕 τ := by
  intro t
  have : {ω | τ ω ≤ t} = (Prod.mk t) ⁻¹' (ProbabilityTheory.stochIco τ (fun _ ↦ ⊤)) := by ext; simp
  rw [this]
  convert hτ.preimage (measurable_generateFrom (fun A hA ↦ ?_))
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hA
  classical
  obtain ⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩ := hA <;> rw [Set.mk_preimage_prod_right_eq_if]
  · split_ifs
    · grind
    · convert MeasurableSet.empty
  · split_ifs with h
    · exact (𝓕.mono h.le) A hA
    · convert MeasurableSet.empty
end IsPredictableTime

end Preorder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

variable {mΩ} {P : Measure Ω}

end MeasureTheory


