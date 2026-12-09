-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FinitePaymentAdapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:48:08.531176+00:00
-- url     : https://prove2.me/submissions/bca2c7bf-e0ec-405d-96bb-281467c55c08

import Theorems.hex_9a.hex_73.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentRightLimit
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Finite left-continuous payments chosen using arbitrary stopped history
remain adapted both on deterministic grids and on grids delayed by recovery. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (n : ℕ) (T : Fin n → Ω → ℝ≥0∞)
    (hT : ∀ i, IsStoppingTime 𝓕 (fun ω => (T i ω : WithTop ℝ≥0)))
    (d : Fin n → Ω → ℝ)
    (hd : ∀ i, Measurable[(hT i).measurableSpace] (d i))
    (hd0 : ∀ i ω, 0 ≤ d i ω) :
    let D (t : ℝ≥0) (ω : Ω) := ∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0
    IsDividendStrategy 𝓕 D ∧ Measurable (Function.uncurry D) ∧
    ∀ t ω, rightLimit D t ω = ∑ i, if T i ω ≤ (t:ℝ≥0∞) then d i ω else 0 := by
  dsimp only
  let D (t : ℝ≥0) (ω : Ω) := ∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0
  have H (ω : Ω) := Bridges.m4FinitePaymentRightLimit n (fun i => T i ω) (fun i => d i ω) (fun i => hd0 i ω)
  refine ⟨⟨fun ω => (H ω).1,fun ω => (H ω).2.1,fun ω => (H ω).2.2.1,?_⟩,?_,?_⟩
  · intro t
    change Measurable[𝓕 t] (D t)
    apply Finset.measurable_sum
    intro i _
    let C : Set Ω := {ω | T i ω < (t:ℝ≥0∞)}
    have hC : MeasurableSet[𝓕 t] C := (hT i).measurableSet_lt t
    have H' : Measurable[𝓕 t] (C.indicator (d i)) := by
      intro A hA
      have hB := ((hd i) hA).2 t
      have he : C ∩ ((d i) ⁻¹' A) =
          (((d i) ⁻¹' A) ∩ {ω | (T i ω : WithTop ℝ≥0) ≤ t}) ∩ C := by
        ext ω
        change (((T i ω) < (t:ℝ≥0∞)) ∧ d i ω ∈ A) ↔
          (d i ω ∈ A ∧ T i ω ≤ (t:ℝ≥0∞)) ∧ ((T i ω) < (t:ℝ≥0∞))
        exact ⟨fun h => ⟨⟨h.2,h.1.le⟩,h.1⟩,fun h => ⟨h.2,h.1.1⟩⟩
      have hMe : MeasurableSet[𝓕 t] (C ∩ ((d i) ⁻¹' A)) := he ▸ hB.inter hC
      by_cases h0 : (0:ℝ) ∈ A
      · have he' : (C.indicator (d i)) ⁻¹' A = C ∩ ((d i) ⁻¹' A) ∪ Cᶜ := by
          ext ω
          by_cases h : ω ∈ C <;> simp [h,h0]
        exact he' ▸ hMe.union hC.compl
      · have he' : (C.indicator (d i)) ⁻¹' A = C ∩ ((d i) ⁻¹' A) := by
          ext ω
          by_cases h : ω ∈ C <;> simp [h,h0]
        exact he' ▸ hMe
    have he : C.indicator (d i) = (fun a => if T i a < (t : ℝ≥0∞) then d i a else 0) := by
      funext a
      by_cases h : T i a < (t : ℝ≥0∞) <;> simp [C,h]
    exact he ▸ H'
  · change Measurable (fun z : ℝ≥0 × Ω => D z.1 z.2)
    apply Finset.measurable_sum
    intro i _
    have hTm : Measurable (T i) := (hT i).measurable.mono (hT i).measurableSpace_le le_rfl
    have hdi : Measurable (d i) := (hd i).mono (hT i).measurableSpace_le le_rfl
    exact Measurable.ite (measurableSet_lt (hTm.comp measurable_snd)
      (ENNReal.continuous_coe.measurable.comp measurable_fst)) (hdi.comp measurable_snd) measurable_const
  · intro t ω
    exact (H ω).2.2.2 t
