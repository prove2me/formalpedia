-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.remove_path_stop_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:23:28.190015+00:00
-- url     : https://prove2.me/submissions/23d02fc5-88e8-41bb-af19-5259049895cd

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E) (𝓕 : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → E)
    (hYm : Measurable (fun z : ℝ≥0×Ω => Y z.1 z.2))
    (hBounded : ∀ (S : Ω → ℝ≥0), Measurable S →
      IsStoppingTime 𝓕 (fun w => (S w : WithTop ℝ≥0)) →
      ∀ (M : ℝ≥0), (∀ w, S w ≤ M) →
      ∀ A : Set Ω, (∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | S w ≤ s})) →
      (P.restrict A).map (fun w => Y (S w) w) = P A • ν)
    (S : Ω → ℝ≥0) (hmS : Measurable S)
    (hS : IsStoppingTime 𝓕 (fun w => (S w : WithTop ℝ≥0)))
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | S w ≤ s})) :
    (P.restrict A).map (fun w => Y (S w) w) = P A • ν := by
  let G (U : Ω → ℝ≥0) (w : Ω) := Y (U w) w
  have hmG (U : Ω → ℝ≥0) (hU : Measurable U) : Measurable (G U) :=
    hYm.comp (hU.prodMk measurable_id)
  let C (k : ℕ) := A ∩ {w | S w ≤ (k : ℝ≥0)}
  let Sclip (k : ℕ) (w : Ω) := min (S w) (k : ℝ≥0)
  have hc k : MeasurableSet (C k) := 𝓕.le _ _ (hA k)
  have hmClip (k : ℕ) : Measurable (Sclip k) := hmS.min measurable_const
  have hCut (k : ℕ) (s : ℝ≥0) : {w | Sclip k w ≤ s} =
      if (k : ℝ≥0) ≤ s then univ else {w | S w ≤ s} := by
    by_cases h : (k : ℝ≥0) ≤ s <;> ext w <;> simp [Sclip,min_le_iff,h]
  have hStopClip (k : ℕ) : IsStoppingTime 𝓕 (fun ω => (Sclip k ω : WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[𝓕 t] {ω | (Sclip k ω : WithTop ℝ≥0) ≤ t}
    simp only [WithTop.coe_le_coe]
    rw [hCut]
    split
    · exact MeasurableSet.univ
    · simpa only [WithTop.coe_le_coe] using hS t
  have hCstop (k : ℕ) (s : ℝ≥0) : MeasurableSet[𝓕 s] (C k ∩ {w | Sclip k w ≤ s}) := by
    rw [hCut]
    split
    · rename_i h
      rw [inter_univ]
      exact 𝓕.mono h _ (hA k)
    · rename_i h
      have h' : s ≤ (k : ℝ≥0) := le_of_lt (lt_of_not_ge h)
      have H : C k ∩ {w | S w ≤ s} = A ∩ {w | S w ≤ s} := by
        ext w
        constructor
        · intro hw; exact ⟨hw.1.1,hw.2⟩
        · intro hw; exact ⟨⟨hw.1, (show S w ≤ s from hw.2).trans h'⟩,hw.2⟩
      rw [H]
      exact hA s
  have hMono : Monotone C := by
    intro k j hj w hw
    exact ⟨hw.1,(show S w ≤ (k : ℝ≥0) from hw.2).trans (Nat.cast_le.mpr hj)⟩
  have hUnion : (⋃ k, C k) = A := by
    ext w
    constructor
    · intro hw; exact (mem_iUnion.mp hw).choose_spec.1
    · intro hw
      obtain ⟨k,hk⟩ := exists_nat_ge (S w)
      exact mem_iUnion.mpr ⟨k,hw,hk⟩
  change (P.restrict A).map (G S) = _
  ext1 B hB
  have hmB : MeasurableSet ((G S) ⁻¹' B) := hmG _ hmS hB
  have hLaw (k : ℕ) : P ((G S) ⁻¹' B ∩ C k) = P (C k)*ν B := by
    have H := congrArg (fun μ : Measure E => μ B)
      (hBounded (Sclip k) (hmClip k) (hStopClip k) k (fun _ => min_le_right _ _) (C k) (hCstop k))
    change (P.restrict (C k)).map (G (Sclip k)) B = _ at H
    rw [Measure.map_apply (hmG _ (hmClip k)) hB,
      Measure.restrict_apply (hmG _ (hmClip k) hB),Measure.smul_apply,smul_eq_mul] at H
    convert H using 2
    ext w
    simp only [mem_inter_iff,mem_preimage]
    by_cases hw : w ∈ C k
    · have h': S w ≤ (k:ℝ≥0) := hw.2
      have hEq : G (Sclip k) w = G S w := by simp [Sclip,G,min_eq_left h']
      simp [hw,hEq]
    · simp [hw]
  rw [Measure.map_apply (hmG _ hmS) hB,Measure.restrict_apply hmB,Measure.smul_apply,smul_eq_mul,← hUnion,inter_iUnion]
  have hMono' : Monotone (fun k => (G S) ⁻¹' B ∩ C k) :=
    fun _ _ hj => inter_subset_inter_right _ (hMono hj)
  rw [hMono'.measure_iUnion,hMono.measure_iUnion,ENNReal.iSup_mul]
  simp_rw [hLaw]
