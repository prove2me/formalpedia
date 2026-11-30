-- Prove2me | solution 1 for MetricTSPSublinear.final_estimate_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:01:08.940537+00:00
-- url     : https://prove2.me/submissions/de952569-82fc-4d55-94e2-da08e2bda1bf

import Mathlib

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m) (Z Zhat : ℕ → Ω → ℝ)
    (Ustar ε EZ : ℝ) (hU : 0 < Ustar) (hε : 0 < ε)
    (hind : ProbabilityTheory.iIndepFun Z P) (hmeas : ∀ i, Measurable (Z i))
    (hrange : ∀ i ω, 0 ≤ Z i ω ∧ Z i ω ≤ 2 * Ustar)
    (hmean : ∀ i, ∫ ω, Z i ω ∂P = EZ)
    (hhat : ∀ i ω, |Zhat i ω - Z i ω| ≤ ε * Ustar / 16) :
    P.real {ω | ε * Ustar / 8 < |(∑ i ∈ Finset.range m, Zhat i ω) / m - EZ|}
      ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 512) := by
  set t : ℝ := m * (ε * Ustar / 16) with ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 ≤ t := by positivity
  set X : ℕ → Ω → ℝ := fun i ω => Z i ω - EZ with hX
  -- sub-Gaussian parameter
  set c : NNReal := ‖Ustar‖₊ ^ 2 with hc
  have hcR : (c : ℝ) = Ustar ^ 2 := by
    simp only [hc, NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs]
  have hsubG : ∀ i, HasSubgaussianMGF (X i) c P := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := Z i) (a := 0) (b := 2 * Ustar)
      (hmeas i).aemeasurable (Filter.Eventually.of_forall fun ω => ⟨(hrange i ω).1, (hrange i ω).2⟩)
    simpa [hX, hmean i] using this
  have hindX : iIndepFun X P := hind.comp (fun _ x => x - EZ) (fun _ => measurable_id.sub_const _)
  have hindN : iIndepFun (fun i => -X i) P :=
    hind.comp (fun _ x => -(x - EZ)) (fun _ => (measurable_id.sub_const _).neg)
  have hexp : Real.exp (-t ^ 2 / (2 * m * c)) = Real.exp (-(m : ℝ) * ε ^ 2 / 512) := by
    congr 1; rw [hcR, ht]; field_simp; ring
  have h1 : P.real {ω | t ≤ ∑ i ∈ range m, X i ω} ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 512) := by
    rw [← hexp]; exact HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindX (fun i _ => hsubG i) ht0
  have h2 : P.real {ω | t ≤ ∑ i ∈ range m, (-X i) ω} ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 512) := by
    rw [← hexp]; exact HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindN (fun i _ => (hsubG i).neg) ht0
  -- inclusion of events
  have hsub : {ω | ε * Ustar / 8 < |(∑ i ∈ range m, Zhat i ω) / m - EZ|} ⊆
      {ω | t ≤ ∑ i ∈ range m, X i ω} ∪ {ω | t ≤ ∑ i ∈ range m, (-X i) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hdiff : |∑ i ∈ range m, Zhat i ω - ∑ i ∈ range m, Z i ω| ≤ m * (ε * Ustar / 16) := by
      rw [← sum_sub_distrib]
      calc |∑ i ∈ range m, (Zhat i ω - Z i ω)| ≤ ∑ i ∈ range m, |Zhat i ω - Z i ω| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range m, ε * Ustar / 16 := sum_le_sum fun i _ => hhat i ω
        _ = m * (ε * Ustar / 16) := by simp
    have hsumX : ∑ i ∈ range m, X i ω = ∑ i ∈ range m, Z i ω - m * EZ := by
      simp [hX, sum_sub_distrib]
    have hsumN : ∑ i ∈ range m, (-X i) ω = -(∑ i ∈ range m, Z i ω - m * EZ) := by
      simp [hX, sum_sub_distrib]
    have key : (ε * Ustar / 8) * m < |∑ i ∈ range m, Zhat i ω - m * EZ| := by
      have : (∑ i ∈ range m, Zhat i ω) / m - EZ = (∑ i ∈ range m, Zhat i ω - m * EZ) / m := by
        field_simp
      rw [this, abs_div, abs_of_pos hm', lt_div_iff₀ hm'] at hω
      exact hω
    have hdev : t < |∑ i ∈ range m, Z i ω - m * EZ| := by
      have tri : |∑ i ∈ range m, Zhat i ω - m * EZ| ≤
          |∑ i ∈ range m, Zhat i ω - ∑ i ∈ range m, Z i ω| + |∑ i ∈ range m, Z i ω - m * EZ| := by
        have := abs_add_le (∑ i ∈ range m, Zhat i ω - ∑ i ∈ range m, Z i ω)
          (∑ i ∈ range m, Z i ω - m * EZ)
        simpa using this
      rw [ht]; nlinarith [hdiff, tri, key]
    rcases le_or_gt 0 (∑ i ∈ range m, Z i ω - m * EZ) with hpos | hneg
    · left; simp only [Set.mem_ofPred_eq, hsumX]; rw [abs_of_nonneg hpos] at hdev; exact hdev.le
    · right; simp only [Set.mem_ofPred_eq, hsumN]; rw [abs_of_neg hneg] at hdev; exact hdev.le
  calc P.real {ω | ε * Ustar / 8 < |(∑ i ∈ range m, Zhat i ω) / m - EZ|}
      ≤ P.real ({ω | t ≤ ∑ i ∈ range m, X i ω} ∪ {ω | t ≤ ∑ i ∈ range m, (-X i) ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ ∑ i ∈ range m, X i ω} + P.real {ω | t ≤ ∑ i ∈ range m, (-X i) ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 512) := by linarith
