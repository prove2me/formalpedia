-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.exponentialMarksUnitScaling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:42:54.877364+00:00
-- url     : https://prove2.me/submissions/474e49de-c08f-433a-991f-4beed69f5806

import Theorems.hex_3f.hex_05.Thm_Kyprianou_Ch06_exponentialClockRealMeasureLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Scale independent exponential marks to unit-rate real waiting times. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → NNReal) (hM : ∀ i, Measurable (M i))
    (hInd : iIndepFun M P) (a : NNReal) (ha : 0 < a)
    (hExp : ∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(a : Real) * (t : Real)))) :
    let T : Nat → Omega → Real := fun i w => ((a * M i w : NNReal) : Real)
    (∀ i, Measurable (T i)) ∧ iIndepFun T P ∧
      ∀ i, HasLaw (T i) (expMeasure 1) P := by
  dsimp only
  let g : NNReal → Real := fun x => ((a*x : NNReal) : Real)
  have hg : Measurable g := by fun_prop
  have hmeas (i : Nat) : Measurable (fun w => g (M i w)) := hg.comp (hM i)
  refine ⟨hmeas,hInd.comp (fun _ => g) (fun _ => hg),?_⟩
  intro i
  refine ⟨(hmeas i).aemeasurable,?_⟩
  have hscale : Measurable (fun w => a * M i w) := measurable_const.mul (hM i)
  apply Kyprianou.Ch06.exponentialClockRealMeasureLaw P _ hscale 1 zero_lt_one
  intro t
  have he : {w | t < a * M i w} = {w | t/a < M i w} := by
    ext w
    simp only [mem_setOf_eq]
    rw [div_lt_iff₀ ha, mul_comm]
  rw [he,hExp]
  congr 2
  push_cast
  have ha' : (a : Real) ≠ 0 := by exact_mod_cast ne_of_gt ha
  field_simp
