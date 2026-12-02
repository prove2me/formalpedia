-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.combinedInverseContactStopApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:32:06.430527+00:00
-- url     : https://prove2.me/submissions/5a1d8a0d-2aa5-4a27-87ef-87598ed3fc2c

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_43.hex_1c.Thm_Kyprianou_Ch06_WorkerC3_constructOccupationPositiveInverseTail
import Theorems.hex_ad.hex_cf.Thm_Kyprianou_Ch06_WorkerC3_rawFiltrationRightEnvelope
import Theorems.hex_c4.hex_16.Thm_Kyprianou_Ch06_WorkerC_rawObservationApproximationOfPositiveContactTail
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Approximate the right-envelope inverse of the sum of the given
local time and physical maximum occupation by decreasing genuine contact
stopping times in the original filtration. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0))
    (r : NNReal) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      ∃ T : Omega → WithTop NNReal,
        let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
        let C (t : NNReal) (w : Omega) := L t w + A t w
        IsStopTime G T ∧
        (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
        ∃ R : Nat → Omega → WithTop NNReal,
          (∀ n, IsStopTime F (R n)) ∧
          (∀ w, Antitone (fun n => R n w)) ∧
          (∀ n, P {w | R n w ≠ ⊤ ∧
            X ((R n w).untopD 0) w ≠
              runningMaximum X ((R n w).untopD 0) w} = 0) ∧
          (∀ n, @MeasurableSet Omega (InformationAtStop F (R n))
            {w | R n w ≠ ⊤}) ∧
          (∀ᵐ w ∂P, (∀ n, R n w ≠ ⊤ → T w < R n w) ∧
            (∀ n, T w ≤ R n w) ∧
            Tendsto (fun n => R n w) atTop (nhds (T w))) := by
  obtain ⟨A, hA, T, hT, hEq, hPos⟩ :=
    WorkerC3.constructOccupationPositiveInverseTail
      P F X L hX hL.1 hL hNegativeIrregular r
  refine ⟨A, hA, T, hT, hEq, ?_⟩
  let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
  obtain ⟨_, _, _, hStrict⟩ :=
    WorkerC3.rawFiltrationRightEnvelope F hL.1
  let K (t : NNReal) : Set Omega :=
    {w | T w < (t : WithTop NNReal)}
  let Aevent (_t : NNReal) : Set Omega := Set.univ
  have hK (t : NNReal) : @MeasurableSet Omega (F t) (K t) := by
    have h := hStrict T hT Set.univ (by exact MeasurableSet.univ) t
    simpa [K] using h
  have hAevent (t : NNReal) : @MeasurableSet Omega (F t) (Aevent t) :=
    MeasurableSet.univ
  have hKE (t : NNReal) : ∀ᵐ w ∂P,
      w ∈ K t ↔ T w < (t : WithTop NNReal) := by
    exact Filter.Eventually.of_forall (fun _ => Iff.rfl)
  let mu : Measure NNReal :=
    Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))
  have hAtom (x : NNReal) : mu {x} = 0 := by
    have hPre : (Real.toNNReal ⁻¹' ({x} : Set NNReal)) ∩
        Set.Ici (0 : Real) = {(x : Real)} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_Ici]
      constructor
      · rintro ⟨hy, hy0⟩
        have hy' : (Real.toNNReal y : Real) = (x : Real) :=
          congrArg Subtype.val hy
        rw [Real.coe_toNNReal y hy0] at hy'
        exact hy'
      · rintro rfl
        exact ⟨by simp, by positivity⟩
    change (Measure.map Real.toNNReal
      (volume.restrict (Set.Ici (0 : Real)))) {x} = 0
    have hMeas : Measurable Real.toNNReal := by fun_prop
    rw [Measure.map_apply hMeas (measurableSet_singleton x)]
    rw [Measure.restrict_apply
      (measurableSet_preimage hMeas (measurableSet_singleton x))]
    rw [hPre]
    exact NullSingletonClass.measure_singleton (μ := volume) (x : Real)
  letI : NullSingletonClass mu := ⟨hAtom⟩
  haveI : SFinite mu := by infer_instance
  obtain ⟨R, hR, hAnti, hContact, hStopInfo, hLimits⟩ :=
    WorkerC.rawObservationApproximationOfPositiveContactTail
      P mu F X L hX hL T K Aevent hK hAevent hKE hPos
  refine ⟨R, hR, hAnti, hContact, ?_, hLimits⟩
  intro n
  simpa [Aevent] using hStopInfo n
