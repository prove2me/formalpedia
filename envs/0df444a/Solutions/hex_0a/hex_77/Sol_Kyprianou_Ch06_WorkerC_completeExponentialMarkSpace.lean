-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.completeExponentialMarkSpace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:34:00.772495+00:00
-- url     : https://prove2.me/submissions/4bd85148-cb70-4371-9ea1-03db240bb3a6

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Theorems.hex_c6.hex_da.Thm_Kyprianou_Ch06_WorkerC_independentExponentialMarkProduct
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Complete the countable exponential mark product without changing
the exponential laws or finite-dimensional independence. -/
theorem solution :
    ∃ (Omega : Type) (m : MeasurableSpace Omega),
      ∃ P : @Measure Omega m,
      @IsProbabilityMeasure Omega m P ∧ @Measure.IsComplete Omega m P ∧
      ∃ M : Nat → Omega → NNReal,
        (∀ i, @Measurable Omega NNReal m inferInstance (M i)) ∧
        (∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
          ENNReal.ofReal (Real.exp (-(t : Real)))) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal),
          (∀ i, MeasurableSet (A i)) →
          P {w | ∀ i : Fin k, M i w ∈ A i} = ∏ i : Fin k, P {w | M i w ∈ A i}) := by
  classical
  let P₀ : Measure Unit := Measure.dirac ()
  letI : IsProbabilityMeasure P₀ := by
    constructor
    simp [P₀]
  obtain ⟨Q,hQ,_,ht,hi,_⟩ :=
    Kyprianou.Ch06.WorkerC.independentExponentialMarkProduct P₀ 1 zero_lt_one
  letI : IsProbabilityMeasure Q := hQ
  let Omega := NullMeasurableSpace (Unit × (Nat → NNReal)) Q
  let P := Q.completion
  let M : Nat → Omega → NNReal := fun i w => w.2 i
  have hp : IsProbabilityMeasure P := ⟨by change Q univ = 1; exact hQ.measure_univ⟩
  refine ⟨Omega,inferInstance,P,hp,inferInstance,M,?_,?_,?_⟩
  · intro i
    exact ((measurable_pi_apply i).comp measurable_snd).nullMeasurable.measurable'
  · intro i t
    change Q {z | t < z.2 i} = _
    simpa using ht i t
  · intro k A hA
    change Q {z | ∀ i : Fin k, z.2 i ∈ A i} = ∏ i : Fin k, Q {z | z.2 i ∈ A i}
    exact hi k A hA
