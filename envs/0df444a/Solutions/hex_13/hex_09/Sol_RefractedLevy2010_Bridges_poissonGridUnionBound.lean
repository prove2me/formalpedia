-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonGridUnionBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:28.311158+00:00
-- url     : https://prove2.me/submissions/0111fd70-83a8-4aad-84fb-4136bef3137b

import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i))
    (M : ℝ) (hM : 0 ≤ M)
    (hExp : ∀ i, Integrable (fun ω => Real.exp (C i ω)) P ∧ (∫ ω, Real.exp (C i ω) ∂P) ≤ M)
    (m : ℕ) (a : ℝ) :
    P {ω | ∃ i < m, a ≤ C i ω} ≤ ENNReal.ofReal ((m:ℝ)*M*Real.exp (-a)) := by
  have pTail (i : ℕ) : P {ω | a ≤ C i ω} ≤ ENNReal.ofReal (M*Real.exp (-a)) := by
    let A : Set Ω := {ω | a ≤ C i ω}
    have hA : MeasurableSet A := measurableSet_le measurable_const (hC i)
    have hlo : ENNReal.ofReal (Real.exp a)*P A ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (C i ω)) ∂P := by
      rw [← lintegral_indicator_const hA]
      apply lintegral_mono
      intro ω
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
      · simp [h]
    have hhi : (∫⁻ ω, ENNReal.ofReal (Real.exp (C i ω)) ∂P) ≤ ENNReal.ofReal M := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hExp i).1
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hExp i).2
    have hbound : ENNReal.ofReal (Real.exp a)*P A ≤ ENNReal.ofReal (Real.exp a) *
        ENNReal.ofReal (M*Real.exp (-a)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        show Real.exp a*(M*Real.exp (-a))=M by rw [Real.exp_neg]; field_simp]
      exact hlo.trans hhi
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp hbound
  have heq : {ω | ∃ i < m, a ≤ C i ω} = ⋃ i ∈ Finset.range m, {ω | a ≤ C i ω} := by
    ext ω
    simp
  rw [heq]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range m, ENNReal.ofReal (M*Real.exp (-a)) :=
      Finset.sum_le_sum (fun i _ => pTail i)
    _ = ENNReal.ofReal ((m:ℝ)*M*Real.exp (-a)) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_assoc]
