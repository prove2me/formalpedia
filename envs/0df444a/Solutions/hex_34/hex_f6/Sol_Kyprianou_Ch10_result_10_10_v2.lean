-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_10_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:47:10.305546+00:00
-- url     : https://prove2.me/submissions/3645ab74-3534-4b98-a4e1-42f7cbfd7ad6

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_8d.hex_ad.Thm_Kyprianou_Ch10_Bridges_actualClockSurvivalProbabilityPositive
import Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable
import Theorems.hex_0d.hex_16.Thm_Kyprianou_Ch10_Bridges_zero_exponent_gives_constant_paths
import Theorems.hex_19.hex_46.Thm_Kyprianou_Ch10_Bridges_constant_driver_conditioning_limit
import Theorems.hex_43.hex_96.Thm_Kyprianou_Ch10_Bridges_growing_driver_conditioning_limit
import Theorems.hex_21.hex_f1.Thm_Kyprianou_Ch10_Grey_non_supercritical_mechanism_zero_or_grows

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (theorem10_10_source_typeV2)

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
        theorem10_10_source_typeV2 X T := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro X T hX hL hk hSlope x hx
  obtain ⟨ρ,hρ,hρ0⟩ := hSlope
  have hn : ¬ SupercriticalMechanism (Mechanism.psi T) := by
    rintro ⟨s,hs,hs0⟩
    have he := tendsto_nhds_unique hs hρ
    exact hs0.not_ge (he ▸ hρ0)
  have H := Kyprianou.Ch10.Grey.non_supercritical_mechanism_zero_or_grows T hk hn
  refine ⟨fun q hq => actualClockSurvivalProbabilityPositive X hX x q hx hq,?_⟩
  intro t ht
  have hMeas := conditionedAliveDensityMeasurable X hX x t
  refine ⟨hMeas.1.aemeasurable,?_⟩
  intro A hA
  refine ⟨?_,hMeas.2 A hA⟩
  rcases H with h0 | hg
  · exact constant_driver_conditioning_limit X hX x t hx
      (zero_exponent_gives_constant_paths X T hX hL h0 _) A hA
  · exact growing_driver_conditioning_limit X T hX hL hk hg hn x t hx ht A hA
