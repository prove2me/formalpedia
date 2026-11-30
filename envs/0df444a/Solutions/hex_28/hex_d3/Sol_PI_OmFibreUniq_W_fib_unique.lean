-- Prove2me | solution 1 for PI.OmFibreUniq.W.fib_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:06:42.815285+00:00
-- url     : https://prove2.me/submissions/e41797fd-67f1-4346-8656-cd17a772fb0c

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_1e.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_UniqGen
import Theorems.hex_e2.hex_a1.Thm_PI_OmFibreUniq_W_measure_ext_of_compactOpen
import Theorems.hex_53.hex_f8.Thm_PI_OmFibreUniq_W_fib_compactOpen
import Theorems.hex_18.hex_04.Thm_PI_OmFibreUniq_W_fib_setLIntegral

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
    (hι : Function.Injective ι) (hU : IsOpen U) (fib fib' : X → Measure V)
    (h : IsFibreFamily μ f ι U ν Set.univ fib) (h' : IsFibreFamily μ f ι U ν Set.univ fib') :
    fib = fib' := by
  have hKeq : ∀ K, IsCompact K → IsOpen K → K ⊆ U → ∀ b, fib b K = fib' b K := by
    intro K hKc hKo hKU
    have hK1 := fib_compactOpen h hKc hKo hKU
    have hK2 := fib_compactOpen h' hKc hKo hKU
    have hKm : MeasurableSet K := hKo.measurableSet
    have hm1 : Measurable (fun b => fib b K) := by
      have : (fun b => fib b K) = fun b => ENNReal.ofReal ((fib b K).toReal) := by
        funext b; rw [ENNReal.ofReal_toReal (hK1.1 b).ne]
      rw [this]; exact hK1.2.measurable.ennreal_ofReal
    have hm2 : Measurable (fun b => fib' b K) := by
      have : (fun b => fib' b K) = fun b => ENNReal.ofReal ((fib' b K).toReal) := by
        funext b; rw [ENNReal.ofReal_toReal (hK2.1 b).ne]
      rw [this]; exact hK2.2.measurable.ennreal_ofReal
    have hae : (fun b => fib b K) =ᵐ[ν] fun b => fib' b K :=
      ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1 hm2 fun S hS _ => by
        rw [fib_setLIntegral μ ν f ι U hA hι h hKm S hS, fib_setLIntegral μ ν f ι U hA hι h' hKm S hS]
    have hae' : (fun b => (fib b K).toReal) =ᵐ[ν] fun b => (fib' b K).toReal :=
      hae.mono fun b hb => by simp only at hb ⊢; rw [hb]
    have heq := (hK1.2.ae_eq_iff_eq ν hK2.2).1 hae'
    intro b
    exact (ENNReal.toReal_eq_toReal_iff' (hK1.1 b).ne (hK2.1 b).ne).1 (congrFun heq b)
  funext b
  have h0 : fib b Uᶜ = 0 := measure_mono_null (compl_subset_compl.2 inter_subset_right) (h.1 b)
  have h0' : fib' b Uᶜ = 0 := measure_mono_null (compl_subset_compl.2 inter_subset_right) (h'.1 b)
  exact measure_ext_of_compactOpen hU (fib b) (fib' b) h0 h0' fun K hKc hKo hKU =>
    ⟨(fib_compactOpen h hKc hKo hKU).1 b, hKeq K hKc hKo hKU b⟩
end PI.OmFibreUniq.W
