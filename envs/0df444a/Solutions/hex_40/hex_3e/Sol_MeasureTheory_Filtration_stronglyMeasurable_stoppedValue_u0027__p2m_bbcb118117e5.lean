-- Prove2me | solution 1 for MeasureTheory.Filtration.stronglyMeasurable_stoppedValue_u0027__p2m_bbcb118117e5
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:32:29.158133+00:00
-- url     : https://prove2.me/submissions/2060d098-321e-4025-b686-696a4421ccfb

import Batteries.Tactic.OpenPrivate
import Definitions.hex_2c.hex_40.Def_BrownianMotion_Auxiliary_StoppedValue_F000
import Theorems.hex_da.hex_0e.Thm_MeasureTheory_Filtration_stoppedValue_u0027__eq_stoppedValue_p2m_1b0a11cdd149
import Theorems.hex_b8.hex_98.Thm_MeasureTheory_Filtration_stoppedValue_u0027__of_eq_top_p2m_9b49616e0fda
import Theorems.hex_cd.hex_7a.Thm_MeasureTheory_stronglyMeasurable_stoppedValue
public section
open MeasureTheory
open MeasureTheory
variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}
namespace Filtration
end Filtration
variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {𝓕 : Filtration ι mΩ} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
variable [MeasurableSpace ι] [BorelSpace ι]
open private IsStoppingTime.stronglyMeasurable_limitProcess_indicator_eq_top from Definitions.hex_77.hex_68.Def_BrownianMotion_Auxiliary_StoppedValue_F001
theorem solution [Zero E] [OrderBot ι]
    (hX : IsStronglyProgressive 𝓕 X) (hRC : ∀ ω, _root_.IsRightContinuous (X · ω))
    (hτ : IsStoppingTime 𝓕 τ) :
    StronglyMeasurable[hτ.measurableSpace] (𝓕.stoppedValue' X τ P) := by
  have : 𝓕.stoppedValue' X τ P = {ω | τ ω = ⊤}.piecewise
      ({ω | τ ω = ⊤}.indicator (𝓕.limitProcess X P)) (stoppedValue X τ) := by
    ext ω
    obtain h | h := eq_or_ne (τ ω) ⊤
    · simp [h]
    · simp [h, MeasureTheory.Filtration.stoppedValue_u0027__eq_stoppedValue_p2m_1b0a11cdd149]
  rw [this]
  refine (IsStoppingTime.stronglyMeasurable_limitProcess_indicator_eq_top hτ).piecewise ?_
    (stronglyMeasurable_stoppedValue hX hRC hτ)
  refine (hτ.measurableSet _).2 ⟨hτ.measurableSet_eq_top', fun t ↦ ?_⟩
  convert MeasurableSet.empty
  ext
  simp +contextual
