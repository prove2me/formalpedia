-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ladderLifetimePositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:55:50.99794+00:00
-- url     : https://prove2.me/submissions/51c11b3f-d858-4fff-bb24-adefd5f740d3

import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (a : NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) :
    ∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ s : NNReal, s < delta → inverseLocalTime L s omega ≠ ⊤ := by
  filter_upwards [hL.2.2.2.1] with w hw
  obtain ⟨f, hf, hsupp⟩ := hw.2.2
  have hex : ∃ t : NNReal, 0 < L t w := by
    by_contra hn
    have hz : ∀ t, L t w = 0 := fun t =>
      le_antisymm (le_of_not_gt (fun ht => hn ⟨t, ht⟩)) (zero_le)
    have hfz : f = StieltjesFunction.const NNReal 0 := by
      apply StieltjesFunction.ext
      intro t
      rw [hf, hz]
      rfl
    have hzero : (f.measure + ENNReal.ofReal (L 0 w : Real) •
        Measure.dirac (0 : NNReal)) = 0 := by
      rw [hfz, StieltjesFunction.measure_const, hz]
      simp
    have hcontact : (0 : NNReal) ∈ MaximumContactTimes X w := by
      change X 0 w = runningMaximum X 0 w
      simp [runningMaximum, Icc_self]
    have hmem := subset_closure hcontact
    rw [← hsupp, hzero, Measure.support_zero] at hmem
    exact hmem
  obtain ⟨t, ht⟩ := hex
  refine ⟨L t w, ht, ?_⟩
  intro s hs
  apply (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s |>.mp
  have hle : (L t w : WithTop NNReal) ≤
      sSup ((fun u : NNReal => (L u w : WithTop NNReal)) '' Set.univ) :=
    le_sSup ⟨t, Set.mem_univ _, rfl⟩
  exact (show (s : WithTop NNReal) < (L t w : WithTop NNReal) by exact_mod_cast hs).trans_le hle
