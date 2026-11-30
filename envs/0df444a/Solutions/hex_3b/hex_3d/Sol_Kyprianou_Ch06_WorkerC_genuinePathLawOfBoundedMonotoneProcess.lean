-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.genuinePathLawOfBoundedMonotoneProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:17:06.769641+00:00
-- url     : https://prove2.me/submissions/5ae9e90d-10c4-4545-9342-2231ae97df4e

import Theorems.hex_1b.hex_05.Thm_Kyprianou_Ch06_WorkerC_genuineBivariatePathLawOfModification
import Theorems.hex_22.hex_27.Thm_Kyprianou_Ch06_WorkerC_rightEnvelopeCadlag
import Theorems.hex_d7.hex_92.Thm_Kyprianou_Ch06_WorkerC_normalisedRightEnvelopeModification
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A consistent family of bounded monotone right-continuous laws induces a
probability measure on the genuine bivariate path subtype. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (R : NNReal → Measure Omega) (Q : Measure (NNReal → NNReal × NNReal))
    [IsProbabilityMeasure Q]
    (Y : NNReal → Omega → NNReal × NNReal) (hY : ∀ t, Measurable (Y t))
    (hLaw : ∀ H : NNReal, Q.map (fun z t => z (min t H)) =
      (R H).map (fun w t => Y (min t H) w))
    (hGood : ∀ H : NNReal, ∀ᵐ w ∂R H,
      Monotone (fun t => (Y (min t H) w).1) ∧
      Monotone (fun t => (Y (min t H) w).2) ∧
      ∀ t, ContinuousWithinAt (fun u => Y (min u H) w) (Ici t) t)
    (h0 : ∀ᵐ z ∂Q, z 0 = (0,0))
    (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i, a < d i ∧ d i < b) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
      Monotone (fun t => (p t).2) ∧
      ∀ t, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
    ∃ P : Measure Path, IsProbabilityMeasure P ∧ Measure.map Subtype.val P = Q := by
  classical
  dsimp only
  have hcofinal : ∀ t : NNReal, ∃ i, t < d i := by
    intro t
    obtain ⟨i,hi,_⟩ := hd t (t+1) (lt_add_of_pos_right t zero_lt_one)
    exact ⟨i,hi⟩
  let A (t : NNReal) (z : NNReal → NNReal × NNReal) :=
    sInf ((fun i => (z (d i)).1) '' {i | t < d i})
  let B (t : NNReal) (z : NNReal → NNReal × NNReal) :=
    sInf ((fun i => (z (d i)).2) '' {i | t < d i})
  obtain ⟨hAm,hAmono,hAcont⟩ :=
    Kyprianou.Ch06.WorkerC.rightEnvelopeCadlag d hcofinal
      (fun i (z : NNReal → NNReal × NNReal) => (z (d i)).1) (fun i => (measurable_pi_apply (d i)).fst)
  obtain ⟨hBm,hBmono,hBcont⟩ :=
    Kyprianou.Ch06.WorkerC.rightEnvelopeCadlag d hcofinal
      (fun i (z : NNReal → NNReal × NNReal) => (z (d i)).2) (fun i => (measurable_pi_apply (d i)).snd)
  have hA := Kyprianou.Ch06.WorkerC.normalisedRightEnvelopeModification
    R Q Y hY Prod.fst measurable_fst hLaw (by
      intro H
      filter_upwards [hGood H] with w hw
      exact ⟨hw.1,fun t => (hw.2.2 t).fst⟩) d hd
  have hB := Kyprianou.Ch06.WorkerC.normalisedRightEnvelopeModification
    R Q Y hY Prod.snd measurable_snd hLaw (by
      intro H
      filter_upwards [hGood H] with w hw
      exact ⟨hw.2.1,fun t => (hw.2.2 t).snd⟩) d hd
  let V (t : NNReal) (z : NNReal → NNReal × NNReal) := (A t z,B t z)
  have hmod (t : NNReal) : V t =ᵐ[Q] (fun z => z t) := by
    filter_upwards [hA t,hB t] with z ha hb
    exact Prod.ext ha hb
  apply Kyprianou.Ch06.WorkerC.genuineBivariatePathLawOfModification Q V
    (fun t => (hAm t).prodMk (hBm t)) hmod
  filter_upwards [h0,hmod 0] with z hz hv
  refine ⟨hv.trans hz,hAmono z,hBmono z,?_⟩
  intro t
  refine ⟨(hAcont z t).1.prodMk (hBcont z t).1,?_⟩
  by_cases ht : t = 0
  · exact Or.inl ht
  · obtain ⟨a,ha⟩ := (hAcont z t).2.resolve_left ht
    obtain ⟨b,hb⟩ := (hBcont z t).2.resolve_left ht
    exact Or.inr ⟨(a,b),ha.prodMk_nhds hb⟩
