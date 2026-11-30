-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.normalisedFiniteStopLevyLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:15:49.938281+00:00
-- url     : https://prove2.me/submissions/7998cc9d-272f-48f4-a812-c6f96653b672

import Mathlib
import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_82.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_realLevyOfEqualRawPathLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology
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
    (tau : Omega → WithTop NNReal) (hTau : IsStopTime F tau)
    (hPos : P {w | tau w ≠ ⊤} ≠ 0) :
    let S : Set Omega := {w | tau w ≠ ⊤}
    let Q : Measure Omega := (P S)⁻¹ • P.restrict S
    let Y : NNReal → Omega → Real := fun t w => X ((tau w).untopD 0+t) w-X ((tau w).untopD 0) w
    IsProbabilityMeasure Q ∧ IsRealLevyProcess Q Y ∧ MeasurableSet S := by
  classical
  let S : Set Omega := {w | tau w ≠ ⊤}
  let Q : Measure Omega := (P S)⁻¹ • P.restrict S
  let r (w : Omega) := (tau w).untopD 0
  let Y : NNReal → Omega → Real := fun t w => X (r w+t) w-X (r w) w
  let H : Filtration NNReal (inferInstance : MeasurableSpace Omega) := ⟨F,hF.1.1,hF.1.2⟩
  letI : P.IsComplete := ⟨fun A hA => hF.1.2 0 A (hComplete 0 A hA)⟩
  have hm : Measurable tau := by
    apply measurable_of_Iic
    intro t
    cases t using WithTop.recTopCoe with
    | top => simp
    | coe t => exact H.le t _ (hTau t)
  have hSm : MeasurableSet S := (measurableSet_eq_fun hm measurable_const).compl
  have hfin (w : Omega) (hw : tau w ≠ ⊤) : tau w = (r w : WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hw
    change tau w = (((tau w).untopD 0 : NNReal) : WithTop NNReal)
    rw [← hu,WithTop.untopD_coe]
  obtain ⟨_,hLaw⟩ := WorkerC.generalStoppedLevyPathLaw P H X hX hIndependentOfPast tau hTau r hfin
  have hLaw' := hLaw Set.univ (fun t => by rw [univ_inter]; exact hTau t)
  rw [univ_inter] at hLaw'
  have hQ : IsProbabilityMeasure Q := by
    constructor
    change ((P S)⁻¹ • P.restrict S) univ = 1
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hPos (measure_ne_top P S)
  have hYm (t : NNReal) : Measurable (Y t) := by
    have hr : Measurable r := (WithTop.measurable_untopD 0).comp hm
    have hev (g : Omega → NNReal) (hg : Measurable g) : Measurable (fun w => X (g w) w) :=
      (aemeasurable_iff_measurable (μ := P)).mp
        (Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation
          P X hX.1 (hX.2.2.2.2.mono fun w hw t => (hw t).1) g hg)
    exact (hev _ (hr.add measurable_const)).sub (hev _ hr)
  have hYpath : ∀ᵐ w ∂Q, ∀ t : NNReal,
      ContinuousWithinAt (fun u => Y u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x : Real, Tendsto (fun u => Y u w) (nhdsWithin t (Iio t)) (nhds x)) := by
    have hP : ∀ᵐ w ∂P, ∀ t : NNReal,
        ContinuousWithinAt (fun u => Y u w) (Ici t) t ∧
        (t = 0 ∨ ∃ x : Real, Tendsto (fun u => Y u w) (nhdsWithin t (Iio t)) (nhds x)) := by
      filter_upwards [hX.2.2.2.2] with w hw
      have h := Bridges.shiftedStoppedCadlagV2 (fun t => X t w) (r w) (X (r w) w) 0 ⊤
        (fun t => (hw t).1) (fun t ht => (hw t).2.resolve_left (ne_of_gt ht))
      simp only [ne_eq,not_true_eq_false,false_and,if_false] at h
      intro t
      refine ⟨h.1 t,?_⟩
      by_cases ht : t = 0
      · exact Or.inl ht
      · exact Or.inr (h.2 t (pos_iff_ne_zero.mpr ht))
    exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top P S))).mpr
      (ae_restrict_of_ae hP)
  have hYL : Measure.map (fun w t => Y t w) Q = Measure.map (fun w t => X t w) P := by
    change Measure.map (fun w t => Y t w) ((P S)⁻¹ • P.restrict S) = _
    rw [Measure.map_smul]
    change (P S)⁻¹ • Measure.map (fun w t => X (r w+t) w-X (r w) w) (P.restrict S) = _
    rw [hLaw',← smul_assoc]
    change ((P S)⁻¹ * P S) • Measure.map (fun w t => X t w) P = _
    rw [ENNReal.inv_mul_cancel hPos (measure_ne_top P S),one_smul]
  exact ⟨hQ,WorkerC1.realLevyOfEqualRawPathLaw P Q X Y hX hYm hYpath hYL,hSm⟩
