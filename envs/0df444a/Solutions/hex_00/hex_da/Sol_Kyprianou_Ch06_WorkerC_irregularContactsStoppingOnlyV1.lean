-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularContactsStoppingOnlyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T06:43:47.097707+00:00
-- url     : https://prove2.me/submissions/1c64aa0f-e9c2-4239-8e57-f8bd49565e2a

-- Stopping-only split of 74ebf: T recursion + monotonicity + stopping.
-- Imports Proved main-graph results (0913, 1a65) to avoid stranded.
-- Split file (~90 lines, >5, <250).
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_09.hex_13.Thm_Kyprianou_Ch06_WorkerC1_delayedContactInGivenFiltration
import Theorems.hex_1a.hex_65.Thm_Kyprianou_Ch06_randomStrictDelayedContactStoppingTime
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
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    ∃ (T : Nat → Omega → WithTop NNReal), (∀ w : Omega, T 0 w = 0) ∧ (∀ (n : Nat) (w : Omega), T (n + 1) w = sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | T n w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) ∧ (∀ w : Omega, Monotone (fun n => T n w)) ∧ (∀ n : Nat, IsStopTime F (T n)) := by
  classical
  have hFil : IsFiltration F := hF.1
  have hRC : IsRightContinuousFiltration F := hF.2
  refine ⟨?T, ?hT0, ?hTsucc, ?hMono, ?hStop⟩
  · exact Nat.rec (motive := fun _ => Omega → WithTop NNReal)
      (fun _ => (0 : WithTop NNReal))
      (fun n Tprev w => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | Tprev w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w}))
  · intro w
    rfl
  · intro n w
    rfl
  · intro w
    apply monotone_nat_of_le_succ
    intro n
    show (Nat.rec (motive := fun _ => Omega → WithTop NNReal) (fun _ => (0 : WithTop NNReal))
      (fun n Tprev w => sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | Tprev w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) n w) ≤ _
    induction n generalizing w with
    | zero =>
      show (0 : WithTop NNReal) ≤ _
      exact bot_le
    | succ n ih =>
      apply le_sInf
      rintro _ ⟨r, ⟨hlt, _⟩, rfl⟩
      exact le_of_lt hlt
  · intro n
    induction n with
    | zero =>
      intro t
      have hmem : ∀ w : Omega, w ∈ {w : Omega | (Nat.rec (motive := fun _ => Omega → WithTop NNReal) (fun _ => (0 : WithTop NNReal)) (fun n Tprev w => sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | Tprev w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) 0 w) ≤ (t : WithTop NNReal)} := by
        intro w
        show (0 : WithTop NNReal) ≤ (t : WithTop NNReal)
        exact bot_le
      rw [Set.eq_univ_of_forall hmem]
      exact MeasurableSet.univ
    | succ n ih =>
      have hC : ∀ q : NNReal, IsStopTime F (fun w : Omega =>
          sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | q ≤ r ∧ r ∈ MaximumContactTimes X w})) := by
        intro q
        obtain ⟨hD, -⟩ := Kyprianou.Ch06.WorkerC1.delayedContactInGivenFiltration
          P F X hX hFil hComplete hAdapted q
        exact hD
      have hconcl := Kyprianou.Ch06.randomStrictDelayedContactStoppingTime
        F hFil hRC (MaximumContactTimes X) hC
        (Nat.rec (motive := fun _ => Omega → WithTop NNReal) (fun _ => (0 : WithTop NNReal))
          (fun n Tprev w => sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | Tprev w < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) n) ih
      simpa using hconcl
