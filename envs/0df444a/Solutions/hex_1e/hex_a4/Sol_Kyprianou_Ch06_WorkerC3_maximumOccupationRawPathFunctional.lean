-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.maximumOccupationRawPathFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:24:42.575669+00:00
-- url     : https://prove2.me/submissions/c3fdffdc-356a-42d5-a2d0-dfb3c87d0468

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_79.hex_21.Thm_Kyprianou_Ch03_supInfCadlagDyadicExtremaLimitsV1
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set Topology ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Maximum occupation on a fixed horizon has a measurable raw-path
representation, including for paths on arbitrary sample spaces. -/
theorem solution (r : NNReal) :
    ∃ H : (NNReal → Real) → ENNReal, Measurable H ∧
      ∀ f : NNReal → Real, IsCadlag f →
        H f = (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
          ({t | f t = runningMaximum (fun u (_ : Unit) => f u) t ()} ∩ Icc 0 r) := by
  classical
  obtain ⟨E,hE,hEq⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let G (n : ℕ) (i : Fin (2^n+1)) (z : (NNReal → Real) × NNReal) :=
    E (z.1, (i.val : NNReal) * (z.2 / ((2^n : ℕ) : NNReal)))
  have hG (n : ℕ) (i : Fin (2^n+1)) : Measurable (G n i) :=
    hE.comp (show Measurable (fun z : (NNReal → Real) × NNReal =>
      (z.1,(i.val : NNReal) * (z.2 / ((2^n : ℕ) : NNReal)))) by fun_prop)
  let A (z : (NNReal → Real) × NNReal) :=
    if z.2 = 0 then E z else limsup (fun n => sSup (range (fun i => G n i z))) atTop
  have hA : Measurable A := Measurable.ite
    (measurableSet_eq_fun measurable_snd measurable_const) hE
    (Measurable.limsup (fun n => Measurable.iSup (hG n)))
  let C : Set ((NNReal → Real) × NNReal) := {z | E z = A z}
  have hC : MeasurableSet C := measurableSet_eq_fun hE hA
  let μ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  let ν := μ.restrict (Icc 0 r)
  let H (f : NNReal → Real) := ν {t | (f,t) ∈ C}
  refine ⟨H,measurable_measure_prodMk_left (ν := ν) hC,?_⟩
  intro f hf
  have hRight (t : NNReal) : ContinuousWithinAt f (Ici t) t := (hf t).1
  have heq : {t | (f,t) ∈ C} =
      {t | f t = runningMaximum (fun u (_ : Unit) => f u) t ()} := by
    ext t
    change (E (f,t) = A (f,t)) ↔ _
    rw [hEq f hRight t]
    have hS : A (f,t) = runningMaximum (fun u (_ : Unit) => f u) t () := by
      by_cases ht : t = 0
      · subst t
        simp [A,hEq f hRight,runningMaximum]
      · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
        have hlim := (Kyprianou.Ch03.supInfCadlagDyadicExtremaLimitsV1 f hf t htpos).1
        simpa [A,ht,G,hEq f hRight,runningMaximum,LevyExtrema.SBA.runSup] using hlim.limsup_eq
    rw [hS]
    rfl
  have hm : MeasurableSet {t | (f,t) ∈ C} :=
    hC.preimage (measurable_const.prodMk measurable_id)
  change μ.restrict (Icc 0 r) {t | (f,t) ∈ C} = _
  rw [Measure.restrict_apply hm,heq]
