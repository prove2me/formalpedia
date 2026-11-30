-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.generalStoppedWeightedIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:03:24.505447+00:00
-- url     : https://prove2.me/submissions/264be305-a379-4b1d-85fa-9196ffa51c87

import Mathlib
import Theorems.hex_ce.hex_d3.Thm_Kyprianou_Ch06_WorkerC1_generalStoppedMarkedProduct
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega B : Type} [MeasurableSpace Omega] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (E : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] E →
      P {w | w ∈ E ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P E * P {w | ∀ i, X (times i) w ∈ A i})
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (t : Omega → NNReal) (ht : ∀ w, tau w ≠ ⊤ → tau w = (t w : WithTop NNReal))
    (A : Set Omega) (hA : ∀ s : NNReal, MeasurableSet[F s]
      (A ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (I : Omega → B) (hI : Measurable I)
    (hStopped : ∀ C : Set B, MeasurableSet C → ∀ s : NNReal,
      MeasurableSet[F s] (I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (f : B → Real) (g : (NNReal → Real) → Real) (hf : Measurable f) (hg : Measurable g) :
    let D := A ∩ {w | tau w ≠ ⊤}
    let Y := fun w u => X (t w + u) w - X (t w) w
    (∫ w in D, f (I w) * g (Y w) ∂P) =
      (∫ w in D, f (I w) ∂P) * (∫ w, g (fun u => X u w) ∂P) := by
  let D := A ∩ {w | tau w ≠ ⊤}
  let Q := P.restrict D
  let Y := fun w u => X (t w + u) w - X (t w) w
  let V := fun w u => X u w
  have hV : Measurable V := measurable_pi_lambda _ hX.1
  have hY : AEMeasurable Y Q :=
    (WorkerC.generalStoppedLevyPathLaw P F X hX hIndependent tau hTau t ht).1.mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)
  let K : B × (NNReal → Real) → Real := fun z => f z.1 * g z.2
  have hK : Measurable K := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hprod := WorkerC1.generalStoppedMarkedProduct P F X hX hIndependent tau hTau t ht A hA I hI hStopped
  change Measure.map (fun w => (I w,Y w)) Q = (Q.map I).prod (P.map V) at hprod
  change (∫ w, K (I w,Y w) ∂Q) = (∫ w, f (I w) ∂Q) * (∫ w, g (V w) ∂P)
  rw [← integral_map (hI.aemeasurable.prodMk hY) hK.aestronglyMeasurable, hprod]
  change (∫ z, f z.1 * g z.2 ∂(Q.map I).prod (P.map V)) = _
  rw [integral_prod_mul,integral_map hI.aemeasurable hf.aestronglyMeasurable,
    integral_map hV.aemeasurable hg.aestronglyMeasurable]
