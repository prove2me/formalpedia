-- Prove2me | solution 1 for PI.OmFibreUniq.W.fib_setLIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:33:02.891893+00:00
-- url     : https://prove2.me/submissions/6800e754-f60b-49fe-8820-5e742b66990e

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_1e.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_UniqGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W
open MeasureTheory Topology Set Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped ENNReal
variable {V X Y : Type} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [TotallyDisconnectedSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X]
variable (μ : Measure V) (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
  (f : V → Y) (ι : X → Y) (U : Set V)
namespace PI.OmFibreUniq.W
theorem _root_.solution (hA : ∀ S : Set X, MeasurableSet S → MeasurableSet (f ⁻¹' (ι '' S)))
    (hι : Function.Injective ι) {fib : X → Measure V} (h : IsFibreFamily μ f ι U ν Set.univ fib)
    {K : Set V} (hKm : MeasurableSet K) (S : Set X) (hS : MeasurableSet S) :
    ∫⁻ b in S, fib b K ∂ν = ∫⁻ x in U, (K ∩ f ⁻¹' (ι '' S)).indicator 1 x ∂μ := by
  have hm : MeasurableSet (K ∩ f ⁻¹' (ι '' S)) := hKm.inter (hA S hS)
  rw [h.2.1 _ (measurable_one.indicator hm), ← lintegral_indicator hS]
  congr 1
  funext b
  rw [lintegral_indicator_one hm]
  have hC := h.1 b
  by_cases hb : b ∈ S
  · rw [indicator_of_mem hb]
    apply le_antisymm
    · calc fib b K ≤ fib b ((K ∩ f ⁻¹' (ι '' S)) ∪ (f ⁻¹' {ι b} ∩ U)ᶜ) := by
            apply measure_mono
            intro v hv
            by_cases hv' : v ∈ f ⁻¹' {ι b} ∩ U
            · left
              exact ⟨hv, ⟨b, hb, hv'.1.symm⟩⟩
            · right
              exact hv'
        _ ≤ fib b (K ∩ f ⁻¹' (ι '' S)) + fib b (f ⁻¹' {ι b} ∩ U)ᶜ := measure_union_le _ _
        _ = fib b (K ∩ f ⁻¹' (ι '' S)) := by rw [hC, add_zero]
    · exact measure_mono inter_subset_left
  · have hz : fib b (K ∩ f ⁻¹' (ι '' S)) = 0 := by
      apply measure_mono_null _ hC
      intro v hv hvC
      obtain ⟨b', hb', he⟩ := hv.2
      have : ι b' = ι b := he.trans hvC.1
      rw [hι this] at hb'
      exact hb hb'
    rw [hz]
    simp [hb]
end PI.OmFibreUniq.W
