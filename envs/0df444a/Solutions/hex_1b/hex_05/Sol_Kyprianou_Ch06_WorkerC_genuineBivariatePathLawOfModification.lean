-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.genuineBivariatePathLawOfModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:11:57.01413+00:00
-- url     : https://prove2.me/submissions/eaf7b06f-86c3-436b-9a33-c974b971b863

import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal Topology
set_option autoImplicit false

/-- A measurable cadlag modification induces its law on the genuine
path subtype, with the raw coordinate product only as law codomain. -/
theorem solution (Q : Measure (NNReal → NNReal × NNReal))
    [IsProbabilityMeasure Q]
    (Y : NNReal → (NNReal → NNReal × NNReal) → NNReal × NNReal)
    (hY : ∀ t, Measurable (Y t))
    (hmod : ∀ t, Y t =ᵐ[Q] (fun z => z t))
    (hGood : ∀ᵐ z ∂Q, Y 0 z = (0,0) ∧
      Monotone (fun t : NNReal => (Y t z).1) ∧
      Monotone (fun t : NNReal => (Y t z).2) ∧
      ∀ t : NNReal, ContinuousWithinAt (fun u => Y u z) (Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto (fun u => Y u z) (nhdsWithin t (Iio t)) (nhds x))) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧
      Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
    ∃ R : Measure Path, IsProbabilityMeasure R ∧ Measure.map Subtype.val R = Q := by
  classical
  dsimp only
  let good (p : NNReal → NNReal × NNReal) : Prop :=
    p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧ Monotone (fun t => (p t).2) ∧
    ∀ t, ContinuousWithinAt p (Ici t) t ∧
      (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))
  change ∃ R : Measure (Subtype good), IsProbabilityMeasure R ∧ Measure.map Subtype.val R = Q
  have hzero : good (fun _ => (0,0)) := by
    refine ⟨rfl,monotone_const,monotone_const,?_⟩
    intro t
    exact ⟨continuousWithinAt_const,Or.inr ⟨(0,0),tendsto_const_nhds⟩⟩
  obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hGood)
  let W : (NNReal → NNReal × NNReal) → (NNReal → NNReal × NNReal) :=
    fun z => if z ∈ N then (fun _ => (0,0)) else (fun t => Y t z)
  have hW : Measurable W :=
    measurable_const.ite hNm (measurable_pi_lambda _ hY)
  have hWgood (z : NNReal → NNReal × NNReal) : good (W z) := by
    by_cases hz : z ∈ N
    · simpa [W,hz] using hzero
    · have hh : good (fun t => Y t z) := by
        by_contra h
        exact hz (hN h)
      simpa [W,hz] using hh
  let U : (NNReal → NNReal × NNReal) → Subtype good := fun z => ⟨W z,hWgood z⟩
  have hU : Measurable U := hW.subtype_mk
  let R := Q.map U
  refine ⟨R,Measure.isProbabilityMeasure_map hU.aemeasurable,?_⟩
  change (Q.map U).map Subtype.val = Q
  rw [Measure.map_map measurable_subtype_coe hU]
  change Q.map W = Q
  have hWmod (t : NNReal) : (fun z => W z t) =ᵐ[Q] (fun z => z t) := by
    have hn : ∀ᵐ z ∂Q, z ∉ N := by
      rw [ae_iff]
      simpa using hNz
    filter_upwards [hn,hmod t] with z hz he
    simp [W,hz,he]
  have he := ProbabilityTheory.map_eq_of_forall_ae_eq
    (X := fun t z => W z t) (Y := fun t z => z t)
    hW.aemeasurable measurable_id.aemeasurable hWmod
  change Q.map W = Q.map (fun z => z) at he
  exact he.trans Measure.map_id
