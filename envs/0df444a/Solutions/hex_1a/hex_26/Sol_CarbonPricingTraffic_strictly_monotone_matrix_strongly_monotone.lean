-- Prove2me | solution 1 for CarbonPricingTraffic.strictly_monotone_matrix_strongly_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:28:11.434645+00:00
-- url     : https://prove2.me/submissions/6d4360b2-1f68-454e-939b-51215dfcecfa

import Mathlib

theorem solution {ι : Type} [Fintype ι] (A : ι → ι → ℝ)
    (hA : ∀ z : ι → ℝ, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ι → ℝ, m * ∑ p, z p ^ 2 ≤ ∑ p, z p * ∑ q, A p q * z q := by
  set q : (ι → ℝ) → ℝ := fun z => ∑ p, z p * ∑ r, A p r * z r with hq
  show ∃ m : ℝ, 0 < m ∧ ∀ z : ι → ℝ, m * ∑ p, z p ^ 2 ≤ q z
  by_cases hne : Nonempty ι
  · have hK : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
    have hKne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
      refine ⟨fun _ => 1, ?_⟩
      rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]
    have hqc : Continuous q := by rw [hq]; fun_prop
    obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hKne hqc.continuousOn
    have hu0 : u ≠ 0 := by
      intro h; rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hu; exact zero_ne_one hu
    have hm0 : 0 < q u := hA u hu0
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    refine ⟨q u / Fintype.card ι, div_pos hm0 hcard, fun z => ?_⟩
    by_cases hz : z = 0
    · subst hz; simp [hq]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hscale : q (‖z‖⁻¹ • z) = ‖z‖⁻¹ ^ 2 * q z := by
        simp only [hq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
      have hmem : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
      have h1 : q u ≤ ‖z‖⁻¹ ^ 2 * q z := hscale ▸ hmin hmem
      have h2 : ‖z‖ ^ 2 * q u ≤ q z := by
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z‖)
        rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hzn.ne', one_pow, one_mul] at this
      have h3 : ∑ p, z p ^ 2 ≤ Fintype.card ι * ‖z‖ ^ 2 := by
        have : ∀ p, z p ^ 2 ≤ ‖z‖ ^ 2 := fun p => by
          have := norm_le_pi_norm z p
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        calc ∑ p, z p ^ 2 ≤ ∑ _p : ι, ‖z‖ ^ 2 := Finset.sum_le_sum fun p _ => this p
          _ = Fintype.card ι * ‖z‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc q u / Fintype.card ι * ∑ p, z p ^ 2
          ≤ q u / Fintype.card ι * (Fintype.card ι * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (div_pos hm0 hcard).le
        _ = ‖z‖ ^ 2 * q u := by field_simp
        _ ≤ q z := h2
  · refine ⟨1, one_pos, fun z => ?_⟩
    have : IsEmpty ι := not_nonempty_iff.1 hne
    simp [hq]
