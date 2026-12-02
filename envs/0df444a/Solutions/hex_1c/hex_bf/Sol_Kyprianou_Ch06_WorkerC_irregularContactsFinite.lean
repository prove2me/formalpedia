-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularContactsFinite
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T05:13:52.467157+00:00
-- url     : https://prove2.me/submissions/634201a7-5659-49f7-9644-b1494e047ade
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- 1cbf parent bridge v05: finite contacts from recursion with short gaps.
-- Imports new child C1v2 (recursion+short gaps, Open) plus Proved 357c+9570.
-- Split file (<100 lines, >5 lines). No sorry: sketch conditional on C1v2.
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_13.hex_61.Thm_Kyprianou_Ch06_WorkerC_irregularContactsRecursionWithShortGapsV1
import Theorems.hex_35.hex_7c.Thm_Kyprianou_Ch06_WorkerC2_conditionalShortGapsNonexplosion
import Theorems.hex_95.hex_70.Thm_Kyprianou_Ch06_WorkerC2_divergentStrictContactsCover
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    (∀ᵐ omega ∂P, ∀ t : NNReal, Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧
      X s omega = runningMaximum X s omega}) := by
  classical
  -- Child C1v2 supplies recursion, threshold and uniform short-gap bound.
  obtain ⟨T, d, p, hdpos, hp_lt, hT0, hTsucc, hMono, hStop, hStep⟩ :=
    Kyprianou.Ch06.WorkerC.irregularContactsRecursionWithShortGapsV1
      P F X hX hF hComplete hAdapted hIndependentOfPast hirreg
  -- Nonexplosion from uniform conditional bounds (Proved 357c).
  have hDiverge : ∀ᵐ w ∂P, ∀ t : NNReal, ∃ n, (t : WithTop NNReal) < T n w :=
    Kyprianou.Ch06.WorkerC2.conditionalShortGapsNonexplosion
      P F hF.1 T hStop hMono d hdpos p hp_lt hStep
  -- Divergent strict contacts cover finitely (Proved 9570), pointwise.
  have hFinPath : ∀ᵐ w ∂P, ∀ t : NNReal,
      ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).Finite := by
    filter_upwards [hDiverge] with w hw t
    exact Kyprianou.Ch06.WorkerC2.divergentStrictContactsCover
      (MaximumContactTimes X w) (fun n => T n w)
      (hT0 w) (fun n => hTsucc n w) hw t
  -- Identify set-builder with MaximumContactTimes over Ioc.
  filter_upwards [hFinPath] with w hw t
  have heq : {s : NNReal | 0 < s ∧ s ≤ t ∧ X s w = runningMaximum X s w} =
      ((MaximumContactTimes X w) ∩ Set.Ioc 0 t) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioc,
      MaximumContactTimes]
    tauto
  rw [heq]
  exact hw t
