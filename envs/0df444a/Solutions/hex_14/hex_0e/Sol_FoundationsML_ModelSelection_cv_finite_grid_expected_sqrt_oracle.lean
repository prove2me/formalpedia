-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_finite_grid_expected_sqrt_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:23:38.053134+00:00
-- url     : https://prove2.me/submissions/cd2b7a27-2d72-45a5-b99d-75bbc2295095

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_11.hex_28.Thm_FoundationsML_ModelSelection_cv_finite_grid_expected_one_plus_eps

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (K : ℕ) (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (hR_meas : ∀ j, Measurable (fun S1 => GeneralizationError D c (g S1 j)))
    (kcv : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hkcv_meas : Measurable (fun p : (Fin m1 → X) × (Fin m2 → X) => kcv p.1 p.2))
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (k : Fin K) :
    ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2))
        ∂(Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))) ≤
      ∫ S1, GeneralizationError D c (g S1 k) ∂(Measure.pi (fun _ : Fin m1 => D)) +
        Real.sqrt (2 * (∫ S1, GeneralizationError D c (g S1 k) ∂(Measure.pi (fun _ : Fin m1 => D))) *
          Real.log K / m2) + 2 * Real.log K / m2 := by
  have hK : 0 < K := Fin.pos k
  have hmr : (0 : ℝ) < m2 := by exact_mod_cast hm2
  set μ1 := Measure.pi (fun _ : Fin m1 => D) with hμ1
  set μ2 := Measure.pi (fun _ : Fin m2 => D) with hμ2
  set R := ∫ S1, GeneralizationError D c (g S1 k) ∂μ1 with hR
  have hR0 : 0 ≤ R := integral_nonneg (fun S1 => ENNReal.toReal_nonneg)
  set ℓ := Real.log K / m2 with hℓ
  have hℓ0 : 0 ≤ ℓ := div_nonneg (Real.log_nonneg (by exact_mod_cast hK)) hmr.le
  set u := Real.sqrt (2 * R * Real.log K / m2) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * R * ℓ := by
    rw [hu, Real.sq_sqrt (by positivity), hℓ]; ring
  have e2 : 2 * Real.log K / m2 = 2 * ℓ := by rw [hℓ]; ring
  rw [e2]
  -- for every `ε > 0`, the `(1+ε)` bound
  have key : ∀ ε : ℝ, 0 < ε → ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2)) ∂(μ1.prod μ2) ≤
      R + ℓ + (ε * (R + ℓ / 2) + ℓ / (2 * ε)) := by
    intro ε hε
    have h := cv_finite_grid_expected_one_plus_eps D c m1 m2 hm2 K g hA hR_meas kcv hkcv_meas hsel
      ε hε k
    refine h.trans (le_of_eq ?_)
    rw [← hR, hℓ]; field_simp; ring
  rcases eq_or_lt_of_le hℓ0 with hℓz | hℓpos
  · -- `ℓ = 0`: let `ε → 0`
    rw [← hℓz] at key ⊢
    have hlim : ∀ ε : ℝ, 0 < ε → ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2)) ∂(μ1.prod μ2)
        ≤ R + ε * R := by
      intro ε hε
      have := key ε hε
      simp only [zero_div, add_zero, div_zero] at this
      linarith
    have hfin : ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2)) ∂(μ1.prod μ2) ≤ R := by
      by_contra hc
      push_neg at hc
      set I := ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2)) ∂(μ1.prod μ2)
      have hRpos : 0 < R := by
        by_contra hR'
        push_neg at hR'
        have hR00 : R = 0 := le_antisymm hR' hR0
        have := hlim 1 one_pos
        rw [hR00] at this hc
        linarith
      have := hlim ((I - R) / (2 * R)) (by apply div_pos <;> linarith)
      have e : (I - R) / (2 * R) * R = (I - R) / 2 := by field_simp
      rw [e] at this
      linarith
    linarith
  · set ε := ℓ / (u + ℓ) with hε
    have hε0 : 0 < ε := by positivity
    have hupl : 0 < u + ℓ := by positivity
    have hb : ε * (R + ℓ / 2) + ℓ / (2 * ε) ≤ u + ℓ := by
      rw [hε]
      rw [show ℓ / (u + ℓ) * (R + ℓ / 2) + ℓ / (2 * (ℓ / (u + ℓ))) =
          (2 * ℓ * R + ℓ ^ 2 + (u + ℓ) ^ 2) / (2 * (u + ℓ)) by field_simp]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have := key ε hε0
    linarith
