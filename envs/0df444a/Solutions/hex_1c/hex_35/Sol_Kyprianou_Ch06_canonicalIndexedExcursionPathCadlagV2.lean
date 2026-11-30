-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalIndexedExcursionPathCadlagV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:26:38.544129+00:00
-- url     : https://prove2.me/submissions/4d47b6cd-367c-4331-9ddf-3e66b13cc38a

import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Defs.Filter
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- Càdlàg stopped indexed excursion paths. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∀ᵐ omega ∂P, ∀ s : NNReal, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L s omega = some z →
      (∀ r : NNReal, ContinuousWithinAt z.1 (Set.Ici r) r) ∧
      (∀ r : NNReal, 0 < r → ∃ y : Real, Tendsto z.1 (nhdsWithin r (Set.Iio r)) (nhds y)) := by
  filter_upwards [hX.2.2.2.2] with w hw
  have hR (t : NNReal) := (hw t).1
  have hL (t : NNReal) (ht : 0 < t) : ∃ y : Real,
      Tendsto (fun r => X r w) (nhdsWithin t (Set.Iio t)) (nhds y) := by
    rcases (hw t).2 with h | h
    · exact False.elim ((ne_of_gt ht) h)
    · exact h
  intro s z hz
  unfold indexedExcursionDataV2 at hz
  dsimp only at hz
  split at hz
  next hab =>
    injection hz with he
    subst z
    exact Bridges.shiftedStoppedCadlagV2 (fun r => X r w) _ _ _ _ hR hL
  next => contradiction
