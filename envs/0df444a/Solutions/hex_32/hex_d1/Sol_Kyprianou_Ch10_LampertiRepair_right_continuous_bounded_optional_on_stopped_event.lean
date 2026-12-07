-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_bounded_optional_on_stopped_event
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:48:10.932632+00:00
-- url     : https://prove2.me/submissions/2d5e06e8-00f0-4469-af1f-31d7f3a1f21c

import Theorems.hex_1f.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_bounded_optional_via_uniform_integrability
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

universe u

theorem solution
    {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (σ τ : Ω → ℝ≥0) (hσ : IsStoppingTime F (fun w => (σ w : WithTop ℝ≥0)))
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (hστ : ∀ w, σ w ≤ τ w) (T : ℝ≥0) (hT : ∀ w, τ w ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ w in A, M (σ w) w ∂P) = ∫ w in A, M (τ w) w ∂P := by
  classical
  have hAσ (t : ℝ≥0) : MeasurableSet[F t] (A ∩ {w | (σ w : WithTop ℝ≥0) ≤ t}) :=
    ((hσ.measurableSet A).mp hA).2 t
  have hAm : MeasurableSet A := hσ.measurableSpace_le A hA
  let χ := A.piecewise τ σ
  have hχ : IsStoppingTime F (fun w => (χ w : WithTop ℝ≥0)) := by
    intro t
    have H : {w | (χ w : WithTop ℝ≥0) ≤ t} =
        ((A ∩ {w | (σ w : WithTop ℝ≥0) ≤ t}) ∩ {w | (τ w : WithTop ℝ≥0) ≤ t}) ∪
          ({w | (σ w : WithTop ℝ≥0) ≤ t} \ (A ∩ {w | (σ w : WithTop ℝ≥0) ≤ t})) := by
      ext w
      have h' : (τ w : WithTop ℝ≥0) ≤ t → (σ w : WithTop ℝ≥0) ≤ t :=
        fun h => (WithTop.coe_le_coe.mpr (hστ w)).trans h
      by_cases hw : w ∈ A <;> simp [χ, piecewise,hw] <;> exact h'
    rw [H]
    exact ((hAσ t).inter (hτ t)).union ((hσ t).diff (hAσ t))
  have opt (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime F (fun w => (ρ w : WithTop ℝ≥0)))
      (hR : ∀ w, ρ w ≤ T) :
      Integrable (fun w => M (ρ w) w) P ∧ ∫ w, M (ρ w) w ∂P = ∫ w, M 0 w ∂P :=
    Kyprianou.Ch10.LampertiRepair.right_continuous_bounded_optional_via_uniform_integrability P F M hM hr ρ hρ T hR
  have hσO := opt σ hσ (fun w => (hστ w).trans (hT w))
  have hτO := opt τ hτ hT
  have hχO := opt χ hχ (by intro w; by_cases h : w ∈ A <;> simp [χ, piecewise,h,hT,fun w => (hστ w).trans (hT w)])
  have hχEq : (fun w => M (χ w) w) =
      A.piecewise (fun w => M (τ w) w) (fun w => M (σ w) w) := by
    funext w
    by_cases hw : w ∈ A <;> simp [χ,piecewise,hw]
  rw [hχEq, integral_piecewise hAm hτO.1.integrableOn hσO.1.integrableOn] at hχO
  have hsplit := integral_add_compl hAm hσO.1
  linarith [hσO.2,hχO.2]
