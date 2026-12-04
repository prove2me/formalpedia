-- Prove2me | solution 1 for Kyprianou.Ch07.countableVisitBoundFromFiniteSortedTestsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:07:38.893813+00:00
-- url     : https://prove2.me/submissions/ffc57293-5037-42e4-8a2c-7ab776cd47ef

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℕ → NNReal) (H : NNReal → Set Ω)
    (T : NNReal) (c U : ENNReal)
    (hm : ∀ t, MeasurableSet (H t))
    (hgrid : ∀ (k : ℕ) (grid : Fin k → NNReal), StrictMono grid →
      (∀ i, T ≤ grid i) → c * P {w | ∃ i, w ∈ H (grid i)} ≤ U) :
    c * P {w | ∃ i : ℕ, T ≤ s i ∧ w ∈ H (s i)} ≤ U := by
  classical
  let E (n : ℕ) : Set Ω := {w | ∃ i : Fin n, T ≤ s i.val ∧ w ∈ H (s i.val)}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    have he : E n = ⋃ i : {i : Fin n // T ≤ s i.val}, H (s i.val.val) := by
      ext w
      simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun i => hm _
  have he : (⋃ n, E n) = {w | ∃ i : ℕ, T ≤ s i ∧ w ∈ H (s i)} := by
    ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n,i,hi,hw⟩
      exact ⟨i.val,hi,hw⟩
    · rintro ⟨i,hi,hw⟩
      exact ⟨i+1,⟨i,Nat.lt_succ_self i⟩,hi,hw⟩
  have hEν : Monotone E := by
    intro n m hnm w hw
    obtain ⟨i,hi,hw⟩ := hw
    exact ⟨⟨i.val, i.isLt.trans_le hnm⟩,hi,hw⟩
  rw [← he, hEν.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro n
  let S : Finset NNReal := ((Finset.range n).image s).filter (fun u => T ≤ u)
  let e := S.orderIsoOfFin rfl
  let grid (i : Fin S.card) := (e i).val
  have hMono : StrictMono grid := fun i j hij => e.strictMono hij
  have hT (i : Fin S.card) : T ≤ grid i := (Finset.mem_filter.mp (e i).property).2
  have hsub : E n ⊆ {w | ∃ i : Fin S.card, w ∈ H (grid i)} := by
    rintro w ⟨i,hi,hw⟩
    have hiS : s i.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩,hi⟩
    refine ⟨e.symm ⟨s i.val, hiS⟩, ?_⟩
    simpa [grid] using hw
  exact (mul_le_mul' le_rfl (measure_mono hsub)).trans (hgrid _ _ hMono hT)

