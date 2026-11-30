-- Prove2me | solution 1 for Kyprianou.Ch06.countableIndependentClockMixing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:33:22.049133+00:00
-- url     : https://prove2.me/submissions/c5453933-efe0-465d-a187-132d8320e81e

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory ProbabilityTheory Set Function
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → Nat) (hT : Measurable T)
    (Y : Nat → Omega → Complex) (hY : ∀ n, Measurable (Y n))
    (hBound : ∀ n w, ‖Y n w‖ ≤ 1)
    (hInd : ∀ n, IndepFun T (Y n) P) :
    (∫ w, Y (T w) w ∂P) = ∫ w, (∫ v, Y (T w) v ∂P) ∂P := by
  let A : Nat → Set Omega := fun n => T ⁻¹' {n}
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    hT (measurableSet_singleton n)
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    exact hij ((show T w = i from hi).symm.trans (show T w = j from hj))
  have hu : (⋃ n, A n) = univ := by
    ext w
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨T w, rfl⟩
  have hL : Measurable (fun w => Y (T w) w) := by
    have h : Measurable (fun z : Nat × Omega => Y z.1 z.2) :=
      measurable_from_prod_countable_right hY
    exact h.comp (hT.prodMk measurable_id)
  have hR : Measurable (fun w => ∫ v, Y (T w) v ∂P) :=
    (measurable_of_countable (fun n => ∫ v, Y n v ∂P)).comp hT
  have hb : ∀ n, ‖∫ v, Y n v ∂P‖ ≤ 1 := by
    intro n
    calc
      _ ≤ ∫ v, ‖Y n v‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _w : Omega, (1 : Real) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall (hBound n))
      _ = 1 := by simp
  have hiL : Integrable (fun w => Y (T w) w) P :=
    (integrable_const (1 : Real)).mono' hL.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hBound (T w) w)
  have hiR : Integrable (fun w => ∫ v, Y (T w) v ∂P) P :=
    (integrable_const (1 : Real)).mono' hR.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hb (T w))
  have splitL := integral_iUnion hA hd (hiL.integrableOn (s := ⋃ n, A n))
  have splitR := integral_iUnion hA hd (hiR.integrableOn (s := ⋃ n, A n))
  rw [hu, Measure.restrict_univ] at splitL splitR
  rw [splitL, splitR]
  congr 1
  funext n
  have heqL : (∫ w in A n, Y (T w) w ∂P) = ∫ w in A n, Y n w ∂P :=
    setIntegral_congr_fun (hA n) (fun w hw => by
      have he : T w = n := hw
      rw [he])
  have heqR : (∫ w in A n, ∫ v, Y (T w) v ∂P ∂P) =
      ∫ w in A n, (∫ v, Y n v ∂P) ∂P :=
    setIntegral_congr_fun (hA n) (fun w hw => by
      have he : T w = n := hw
      rw [he])
  rw [heqL, heqR, ← integral_indicator (hA n), ← integral_indicator (hA n)]
  let f : Nat → Complex := ({n} : Set Nat).indicator (fun _ => 1)
  have hf : Measurable f := measurable_of_countable _
  have he (g : Omega → Complex) :
      (A n).indicator g = fun w => f (T w) * g w := by
    funext w
    by_cases hw : T w = n
    · simp [A, f, hw]
    · simp [A, f, hw]
  rw [he, he]
  have hi := (hInd n).integral_fun_comp_mul_comp hT.aemeasurable
    (hY n).aemeasurable hf.aestronglyMeasurable
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable
      (id : Complex → Complex) (P.map (Y n)))
  change (∫ w, f (T w) * Y n w ∂P) = _
  simp only [id_eq] at hi
  rw [hi, integral_mul_const]
