-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.bounded_exhaustion_stopped_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:44:49.325762+00:00
-- url     : https://prove2.me/submissions/b421aacc-e9ad-42c4-825e-3afc9c0d401f

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsFiniteMeasure P] (A : ℕ → Set Ω) (hA : Monotone A)
    (F : ℕ → Ω → ℝ≥0∞) (D : Ω → ℝ≥0∞)
    (hm : ∀ n, Measurable ((A n).indicator (F n))) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hBound : ∀ n w, w ∈ A n → F n w ≤ K)
    (hExact : ∀ n, Q (A n) = ∫⁻ w in A n, F n w ∂P)
    (hSets : ∀ n, MeasurableSet (A n))
    (hLim : ∀ᵐ w ∂P, w ∈ (⋃ n, A n) →
       Tendsto (fun n => F n w) atTop (nhds (D w))) :
    Q (⋃ n, A n) = ∫⁻ w in ⋃ n, A n, D w ∂P := by
  let B := ⋃ n, A n
  let G (n : ℕ) := (A n).indicator (F n)
  have hLimG : ∀ᵐ w ∂P, Tendsto (fun n => G n w) atTop (nhds (B.indicator D w)) := by
    filter_upwards [hLim] with w hw
    by_cases hwB : w ∈ B
    · rw [indicator_of_mem hwB]
      obtain ⟨j,hj⟩ := mem_iUnion.mp hwB
      apply (hw hwB).congr'
      filter_upwards [eventually_ge_atTop j] with n hn
      exact (indicator_of_mem (hA hn hj) _).symm
    · rw [indicator_of_notMem hwB]
      have hZero (n : ℕ) : G n w = 0 :=
        indicator_of_notMem (fun h => hwB (mem_iUnion.mpr ⟨n,h⟩)) _
      simp only [hZero,tendsto_const_nhds]
  have hLimit := tendsto_lintegral_of_dominated_convergence (μ := P) (F := G) (fun _ => K)
    hm (fun n => Eventually.of_forall (fun w => by
      by_cases hw : w ∈ A n
      · simpa only [G,indicator_of_mem hw] using hBound n w hw
      · simp [G,indicator_of_notMem hw]))
    (by simpa only [lintegral_const] using ENNReal.mul_ne_top hK (measure_ne_top P univ)) hLimG
  have hEq (n : ℕ) : (∫⁻ w, G n w ∂P) = Q (A n) := by
    rw [lintegral_indicator (hSets n), ← hExact]
  simp_rw [hEq] at hLimit
  rw [lintegral_indicator (MeasurableSet.iUnion hSets)] at hLimit
  exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop hA) hLimit
