-- Prove2me | solution 1 for Kyprianou.Ch06.closedEntranceZeroOneWithoutCompleteness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:01:51.820857+00:00
-- url     : https://prove2.me/submissions/eae3fd06-656c-4703-b22d-8d3aad3a43c4

import Theorems.hex_8a.hex_0e.Thm_Kyprianou_Ch06_WorkerC_closedEntranceZeroOneComplete
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Closed entrance regularity dichotomy without a completeness assumption. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Ici 0) ∨ IsIrregularFor P X 0 (Ici 0) := by
  let Y0 : NNReal → Omega → ℝ := fun t w => X t w - X 0 w
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => Y0 t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hEq : ∀ᵐ w ∂P, ∀ t, Y0 t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    change X t w - X 0 w = X t w
    rw [hw,sub_zero]
  have hEqC : ∀ᵐ w ∂P.completion, ∀ t, Y t w = X t w := hEq
  have hm0 (t : NNReal) : Measurable (Y0 t) := (hX.1 t).sub (hX.1 0)
  have hm (t : NNReal) : Measurable (Y t) := fun _ hs => (hm0 t hs).nullMeasurableSet
  have hmapf (f : Omega → ℝ) (hf : Measurable f) :
      P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
    have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
      fun _ hs => (hf hs).nullMeasurableSet
    ext A hA
    rw [Measure.map_apply hfc hA,Measure.map_apply hf hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨hm,Eventually.of_forall (fun w => by simp [Y,Y0]),?_,?_,?_⟩
    · intro s t
      have h1 : (fun w : NullMeasurableSpace Omega P => Y (s+t) w-Y s w) =
          (fun w : NullMeasurableSpace Omega P => X (s+t) w-X s w) := by
        funext w
        dsimp [Y,Y0]
        ring
      rw [h1, hmapf (fun w => X (s+t) w-X s w) ((hX.1 (s+t)).sub (hX.1 s))]
      have hh : Y t =ᵐ[P.completion] (fun w : NullMeasurableSpace Omega P => X t w) :=
        hEqC.mono (fun w hw => hw t)
      rw [Measure.map_congr hh,hmapf (X t) (hX.1 t)]
      exact hX.2.2.1 s t
    · intro n ts hts A hA
      change P {w | ∀ i : Fin n, Y0 (ts i.succ) w-Y0 (ts i.castSucc) w ∈ A i} =
        ∏ i : Fin n, P {w | Y0 (ts i.succ) w-Y0 (ts i.castSucc) w ∈ A i}
      have hdiff (u v : NNReal) (w : Omega) :
          Y0 u w - Y0 v w = X u w - X v w := by
        dsimp [Y0]
        ring
      simp only [hdiff]
      exact hX.2.2.2.1 n ts hts A hA
    · have hc : ∀ᵐ w ∂P.completion, ∀ t : NNReal,
          ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
          (t = 0 ∨ ∃ r : ℝ, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds r)) :=
        hX.2.2.2.2
      filter_upwards [hEqC,hc] with w hw hcw
      have heq : (fun t => Y t w) = fun t => X t w := funext hw
      change ∀ t : NNReal, ContinuousWithinAt (fun u => Y u w) (Ici t) t ∧
        (t = 0 ∨ ∃ r : ℝ, Tendsto (fun u => Y u w) (nhdsWithin t (Iio t)) (nhds r))
      rw [heq]
      exact hcw
  have he : {w | firstEntranceTime Y0 0 (Ici 0) w = 0} =ᵐ[P]
      {w | firstEntranceTime X 0 (Ici 0) w = 0} := by
    filter_upwards [hEq] with w hw
    have heq : firstEntranceTime Y0 0 (Ici 0) w = firstEntranceTime X 0 (Ici 0) w := by
      unfold firstEntranceTime
      simp only [hw]
    apply propext
    change (firstEntranceTime Y0 0 (Ici 0) w = 0) ↔ (firstEntranceTime X 0 (Ici 0) w = 0)
    rw [heq]
  rcases WorkerC.closedEntranceZeroOneComplete P.completion Y hY with h|h
  · left
    unfold IsRegularFor at h ⊢
    change P {w | firstEntranceTime Y0 0 (Ici 0) w = 0} = 1 at h
    rwa [measure_congr he] at h
  · right
    unfold IsIrregularFor at h ⊢
    change P {w | firstEntranceTime Y0 0 (Ici 0) w = 0} = 0 at h
    rwa [measure_congr he] at h
