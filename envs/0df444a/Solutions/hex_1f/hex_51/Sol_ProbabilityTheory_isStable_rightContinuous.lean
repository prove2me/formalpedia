-- Prove2me | solution 1 for ProbabilityTheory.isStable_rightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:56:23.5535+00:00
-- url     : https://prove2.me/submissions/92c1389f-ea9a-4782-b0b6-ee8be61bc33d

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000
import Theorems.hex_8f.hex_81.Thm_ProbabilityTheory_isStable_pathwise
open MeasureTheory Filter
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
section LinearOrder
variable [Zero E] [TopologicalSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}
end LinearOrder
variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [Zero E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}
variable [TopologicalSpace E]
theorem solution :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ ∀ ω, IsRightContinuous (X · ω)) := by
  refine isStable_pathwise (fun X i ↦ ContinuousWithinAt X (Set.Ioi i) i) (fun _ ↦ by fun_prop)
    ?_ ?_
  · intro X a hX i hai
    specialize hX i
    have h_eq : (fun x ↦ X (min x a)) =ᶠ[𝓝[>] i] fun _ ↦ X a := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [] with j hji
      rw [min_eq_right]
      grind
    refine (EventuallyEq.congr_continuousWithinAt h_eq ?_).mpr ?_
    · simp [hai]
    · fun_prop
  · intro X Y i hXY
    refine EventuallyEq.congr_continuousWithinAt ?_ ?_
    · rw [eventuallyEq_nhdsWithin_iff]
      obtain ⟨k, hik, hk⟩ := hXY
      filter_upwards [eventually_lt_nhds hik] with j hjk _
      exact hk j hjk
    · obtain ⟨k, hik, hk⟩ := hXY
      exact hk i hik
