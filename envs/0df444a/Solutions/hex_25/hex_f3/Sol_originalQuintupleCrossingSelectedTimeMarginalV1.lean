-- Prove2me | solution 1 for originalQuintupleCrossingSelectedTimeMarginalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:42:49.582738+00:00
-- url     : https://prove2.me/submissions/8f436b9f-5f38-4f30-a557-d09278a17717

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open Set Filter MeasureTheory Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (Pi : Measure ℝ) (U Uhat : Measure (NNReal × ℝ))
    (As At : Set NNReal) (hAs : MeasurableSet As) (hAt : MeasurableSet At)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
    (∫⁻ sh : NNReal × ℝ in {sh | sh.1 ∈ As ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x},
        (∫⁻ tz : NNReal × ℝ in {tz | tz.1 ∈ At ∧ 0 ≤ tz.2},
          (if (x-sh.2) ∈ Icc (0 : ℝ) x ∧ (x-sh.2+tz.2) ∈ Ici (0 : ℝ)
           then Pi {z : ℝ | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Ioi y}
           else 0) ∂Uhat) ∂U) =
      ∫⁻ h in Icc 0 x, ∫⁻ z : NNReal × ℝ in {z | z.1 ∈ At ∧ 0 ≤ z.2},
        Pi (Ioi (y+x-h+z.2)) ∂Uhat ∂V := by
  let A : Set (NNReal × ℝ) := Prod.snd ⁻¹' Icc (0:ℝ) x
  let B : Set (NNReal × ℝ) := {tz | tz.1 ∈ At ∧ 0 ≤ tz.2}
  let C : Set (NNReal × ℝ) := Prod.fst ⁻¹' As
  let V := (U.restrict C).map Prod.snd
  have hA : MeasurableSet A := measurableSet_Icc.preimage measurable_snd
  have hB : MeasurableSet B := (hAt.preimage measurable_fst).inter
    (measurableSet_Ici.preimage measurable_snd)
  have hC : MeasurableSet C := hAs.preimage measurable_fst
  have heA : {sh : NNReal × ℝ | sh.1 ∈ As ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x} = A ∩ C := by
    ext sh
    change (sh.1 ∈ As ∧ (0 ≤ sh.2 ∧ sh.2 ≤ x)) ↔
      ((0 ≤ sh.2 ∧ sh.2 ≤ x) ∧ sh.1 ∈ As)
    exact and_comm
  let f (h : ℝ) := ∫⁻ z : NNReal × ℝ in B, Pi (Ioi (y+x-h+z.2)) ∂Uhat
  have hf : Monotone f := by
    intro a b hab
    apply lintegral_mono
    intro z
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  change _ = ∫⁻ h in Icc 0 x, f h ∂V
  rw [heA,← Measure.restrict_restrict hA,← lintegral_indicator measurableSet_Icc,
    show V = (U.restrict C).map Prod.snd from rfl,
    lintegral_map (hf.measurable.indicator measurableSet_Icc) measurable_snd]
  have hEq : (fun p : NNReal × ℝ => (Icc (0:ℝ) x).indicator f p.2) =
      A.indicator (fun p : NNReal × ℝ => f p.2) := by
    funext p
    by_cases hp : p ∈ A
    · have hz : p.2 ∈ Icc (0:ℝ) x := hp
      rw [indicator_of_mem hz,indicator_of_mem hp]
    · have hz : p.2 ∉ Icc (0:ℝ) x := hp
      rw [indicator_of_notMem hz,indicator_of_notMem hp]
  rw [hEq,lintegral_indicator hA]
  apply setLIntegral_congr_fun hA
  intro sh hs
  have hs' : sh.2 ∈ Icc (0:ℝ) x := hs
  change _ = f sh.2
  unfold f
  apply setLIntegral_congr_fun hB
  intro tz ht
  have ht' : 0 ≤ tz.2 := ht.2
  have hCond : (x-sh.2) ∈ Icc (0 : ℝ) x ∧ (x-sh.2+tz.2) ∈ Ici (0 : ℝ) := by
    change (0 ≤ x-sh.2 ∧ x-sh.2 ≤ x) ∧ 0 ≤ x-sh.2+tz.2
    exact ⟨⟨by linarith [hs'.2],by linarith [hs'.1]⟩,by linarith [hs'.2]⟩
  have he : {z : ℝ | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Ioi y} =
      Ioi (y+x-sh.2+tz.2) := by
    ext q
    change (0 < q-(x-sh.2+tz.2) ∧ y < q-(x-sh.2+tz.2)) ↔ y+x-sh.2+tz.2 < q
    constructor
    · intro h; linarith [h.2]
    · intro h; constructor <;> linarith
  simp only [hCond,he,true_and,if_true]
