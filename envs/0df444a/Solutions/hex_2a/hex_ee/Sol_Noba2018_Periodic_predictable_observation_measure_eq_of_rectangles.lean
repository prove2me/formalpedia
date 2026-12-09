-- Prove2me | solution 1 for Noba2018.Periodic.predictable_observation_measure_eq_of_rectangles
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:52:54.766938+00:00
-- url     : https://prove2.me/submissions/be3639af-1451-408f-88d4-f7cf2e15cb97

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (M : Measure ℝ≥0) [SFinite M]
    (hM0 : M {0} = 0) (hM : ∀ s : ℝ≥0, M (Ioi s) = (H-s : ℝ≥0))
    (hMtotal : M univ = (H : ℝ≥0∞))
    (hClock : ∀ s ≤ H, ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      (∑' n, P {ω | T n ω ∈ Ioc s H ∧ ω ∈ A}) =
        ((Real.toNNReal r : ℝ≥0∞) * (H-s : ℝ≥0)) * P A)
    (hExt : ∀ μ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable,
      μ univ ≠ ⊤ → μ univ = ν univ →
      (∀ A : Set Ω, MeasurableSet[𝓕 0] A → μ ({0} ×ˢ A) = ν ({0} ×ˢ A)) →
      (∀ s : ℝ≥0, ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
        μ (Ioi s ×ˢ A) = ν (Ioi s ×ˢ A)) → μ = ν) :
    let m := (inferInstance : MeasurableSpace (ℝ≥0 × Ω))
    let obs : Measure (ℝ≥0 × Ω) :=
      Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))
    let vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P
    @Measure.map _ _ m 𝓕.predictable id obs = @Measure.map _ _ m 𝓕.predictable id vol := by
  obtain ⟨-, hTmeas, hTpos, -, -, -, -⟩ := hT
  haveI : IsProbabilityMeasure P := L.isProbability
  dsimp only
  set obs : Measure (ℝ≥0 × Ω) :=
    Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω, ω)) with hobs
  set vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P with hvol
  -- every observation time is positive
  have hpos : ∀ n ω, 0 < T n ω := by
    intro n ω
    obtain ⟨h0, hmono, -⟩ := hTpos ω
    exact lt_of_lt_of_le h0 (hmono.monotone (Nat.zero_le n))
  have hle : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (𝓕.le ⊥ A hA))
      (fun i A hA => measurableSet_Ioi.prod (𝓕.le i A hA))
  have hid : @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) _ 𝓕.predictable id := by
    intro s hs
    simpa using hle s hs
  have hpair : ∀ n, Measurable (fun ω => (T n ω, ω)) :=
    fun n => (hTmeas n).prodMk measurable_id
  -- unfolding the mapped measures on predictable sets
  have hmap : ∀ (μ : Measure (ℝ≥0 × Ω)) (S : Set (ℝ≥0 × Ω)),
      MeasurableSet[𝓕.predictable] S →
      (@Measure.map _ _ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) 𝓕.predictable id μ) S
        = μ S := by
    intro μ S hS
    rw [MeasureTheory.Measure.map_apply hid hS]
    simp
  -- unfolding the observation measure on product-measurable sets
  have hobs_apply : ∀ S : Set (ℝ≥0 × Ω), MeasurableSet S →
      obs S = ∑' n, P {ω | T n ω ≤ H ∧ (T n ω, ω) ∈ S} := by
    intro S hS
    rw [hobs, MeasureTheory.Measure.sum_apply _ hS]
    apply tsum_congr
    intro n
    rw [MeasureTheory.Measure.map_apply (hpair n) hS,
      MeasureTheory.Measure.restrict_apply ((hpair n) hS)]
    congr 1
    ext ω
    simp only [mem_preimage, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h; exact ⟨h.2, h.1⟩
    · intro h; exact ⟨h.2, h.1⟩
  -- the rectangle values of the volume measure
  have hvol_apply : ∀ (U : Set ℝ≥0) (A : Set Ω),
      vol (U ×ˢ A) = (Real.toNNReal r : ℝ≥0∞) * (M U * P A) := by
    intro U A
    rw [hvol, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.prod_prod, smul_eq_mul]
  -- total mass of the observation measure
  have htotal_obs : obs univ = ((Real.toNNReal r : ℝ≥0∞) * (H : ℝ≥0∞)) * P univ := by
    rw [hobs_apply univ MeasurableSet.univ]
    have hset : ∀ n, {ω | T n ω ≤ H ∧ (T n ω, ω) ∈ (univ : Set (ℝ≥0 × Ω))}
        = {ω | T n ω ∈ Ioc (0 : ℝ≥0) H ∧ ω ∈ (univ : Set Ω)} := by
      intro n
      ext ω
      simp only [mem_setOf_eq, mem_univ, and_true, mem_Ioc]
      exact ⟨fun h => ⟨hpos n ω, h⟩, fun h => h.2⟩
    simp_rw [hset]
    have h0 := hClock 0 bot_le univ MeasurableSet.univ
    simpa using h0
  have htotal_vol : vol univ = ((Real.toNNReal r : ℝ≥0∞) * (H : ℝ≥0∞)) * P univ := by
    have h : vol univ = (Real.toNNReal r : ℝ≥0∞) * (M univ * P univ) := by
      have huniv := hvol_apply univ univ
      rwa [Set.univ_prod_univ] at huniv
    rw [h, hMtotal, measure_univ]
    simp [mul_assoc]
  -- conclude by the extensionality principle
  apply hExt
  · -- finiteness of the total observation mass
    rw [hmap obs univ MeasurableSet.univ, htotal_obs, measure_univ, mul_one]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  · rw [hmap obs univ MeasurableSet.univ, hmap vol univ MeasurableSet.univ,
      htotal_obs, htotal_vol]
  · -- rectangles at time zero: no observation occurs at zero, and `M {0} = 0`
    intro A hA
    have hAp : MeasurableSet A := 𝓕.le 0 A hA
    have hpred : MeasurableSet[𝓕.predictable] ({0} ×ˢ A) :=
      measurableSet_predictable_singleton_bot_prod hA
    rw [hmap obs _ hpred, hmap vol _ hpred]
    have hobs0 : obs ({0} ×ˢ A) = 0 := by
      rw [hobs_apply _ ((measurableSet_singleton 0).prod hAp)]
      have hterm : ∀ n, P {ω | T n ω ≤ H ∧ (T n ω, ω) ∈ ({0} ×ˢ A)} = 0 := by
        intro n
        have hempty : {ω | T n ω ≤ H ∧ (T n ω, ω) ∈ ({0} ×ˢ A)} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro ω hω
          simp only [mem_setOf_eq, mem_prod, mem_singleton_iff] at hω
          exact (ne_of_gt (hpos n ω)) hω.2.1
        rw [hempty, measure_empty]
      simp_rw [hterm]
      simp
    rw [hobs0, hvol_apply, hM0]
    simp
  · -- rectangles `Ioi s ×ˢ A`
    intro s A hA
    have hAp : MeasurableSet A := 𝓕.le s A hA
    have hpred : MeasurableSet[𝓕.predictable] (Ioi s ×ˢ A) :=
      measurableSet_predictable_Ioi_prod hA
    rw [hmap obs _ hpred, hmap vol _ hpred, hvol_apply, hM]
    have hset : ∀ n, {ω | T n ω ≤ H ∧ (T n ω, ω) ∈ (Ioi s ×ˢ A)}
        = {ω | T n ω ∈ Ioc s H ∧ ω ∈ A} := by
      intro n
      ext ω
      simp only [mem_setOf_eq, mem_prod, mem_Ioi, mem_Ioc]
      exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩
    rw [hobs_apply _ (measurableSet_Ioi.prod hAp)]
    simp_rw [hset]
    by_cases hsH : s ≤ H
    · rw [hClock s hsH A hA]
      simp [mul_assoc]
    · -- both sides vanish when `s ≥ H`
      have hHle : H ≤ s := le_of_not_ge hsH
      have hzero : ∀ n, P {ω | T n ω ∈ Ioc s H ∧ ω ∈ A} = 0 := by
        intro n
        have hempty : {ω | T n ω ∈ Ioc s H ∧ ω ∈ A} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro ω hω
          simp only [mem_setOf_eq, mem_Ioc] at hω
          exact absurd (le_trans hω.1.2 hHle) (not_le.mpr hω.1.1)
        rw [hempty, measure_empty]
      have hsub : H - s = 0 := tsub_eq_zero_of_le hHle
      simp_rw [hzero]
      simp [hsub]
