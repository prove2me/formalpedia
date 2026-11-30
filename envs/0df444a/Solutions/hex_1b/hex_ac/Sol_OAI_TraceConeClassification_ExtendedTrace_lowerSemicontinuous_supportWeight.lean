-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.lowerSemicontinuous_supportWeight
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:25:46.673335+00:00
-- url     : https://prove2.me/submissions/a28406f1-857e-4447-84c5-dfa8d52e5e0f

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_a5.hex_ba.Def_TraceIdealTransportSupport

set_option autoImplicit false

namespace OAI

noncomputable section
open Filter Topology
open scoped NNReal ENNReal

namespace TraceConeClassification

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

lemma lowerSemicontinuous_supportWeight_oai (τ : ExtendedTrace A) :
    LowerSemicontinuous (fun a : Positive A => if τ a = 0 then (0 : ℝ≥0∞) else ∞) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c = ∞
  · subst c
    simp
  · have he : (fun a : Positive A => if τ a = 0 then (0 : ℝ≥0∞) else ∞) ⁻¹' Set.Iic c =
        τ ⁻¹' Set.Iic 0 := by
      ext a
      by_cases ha : τ a = 0 <;> simp [ha, hc]
    rw [he]
    exact τ.lowerSemicontinuous.isClosed_preimage 0

end ExtendedTrace

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ExtendedTrace.lowerSemicontinuous_supportWeight_oai := @OAI.TraceConeClassification.ExtendedTrace.lowerSemicontinuous_supportWeight_oai
