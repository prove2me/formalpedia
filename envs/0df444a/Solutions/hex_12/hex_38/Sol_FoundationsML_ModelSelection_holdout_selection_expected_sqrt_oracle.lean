-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_expected_sqrt_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:11.265483+00:00
-- url     : https://prove2.me/submissions/c3b7b05b-041f-4260-8784-183572405e50

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_9f.hex_f3.Thm_FoundationsML_ModelSelection_holdout_selection_expected_one_plus_eps

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j)) (j : Fin K) :
    ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      GeneralizationError D c (g j) +
        Real.sqrt (2 * GeneralizationError D c (g j) * Real.log K / m) + 2 * Real.log K / m := by
  have hK : 0 < K := Fin.pos j
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set R := GeneralizationError D c (g j) with hR
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  set ℓ := Real.log K / m with hℓ
  have hℓ0 : 0 ≤ ℓ := div_nonneg (Real.log_nonneg (by exact_mod_cast hK)) hmr.le
  set u := Real.sqrt (2 * R * Real.log K / m) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * R * ℓ := by
    rw [hu, Real.sq_sqrt (by positivity), hℓ]; ring
  have e2 : 2 * Real.log K / m = 2 * ℓ := by rw [hℓ]; ring
  rw [e2]
  rcases eq_or_lt_of_le hℓ0 with hℓz | hℓpos
  · -- `log K = 0`, i.e. `K = 1`: the selection is constant
    have hK1 : K = 1 := by
      have : Real.log K = 0 := by
        have := hℓz.symm; rw [hℓ, div_eq_zero_iff] at this
        rcases this with h | h
        · exact h
        · exact absurd h hmr.ne'
      rcases Real.log_eq_zero.1 this with h | h | h
      · exact absurd h (by exact_mod_cast hK.ne')
      · exact_mod_cast h
      · have : (0 : ℝ) ≤ K := by positivity
        linarith
    subst hK1
    have hconst : ∀ S, sel S = j := fun S => Subsingleton.elim _ _
    have hint : ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) = R := by
      simp only [hconst, integral_const, smul_eq_mul]
      simp [measureReal_def, hR]
    rw [hint, ← hℓz]
    linarith
  · set ε := ℓ / (u + ℓ) with hε
    have hε0 : 0 < ε := by positivity
    have key := holdout_selection_expected_one_plus_eps D c K g hA m hm sel hsel_meas hsel ε hε0 j
    refine key.trans ?_
    have e : (1 + ε) * R + (1 + ε) ^ 2 * Real.log K / (2 * ε * m) =
        R + ℓ + (ε * (R + ℓ / 2) + ℓ / (2 * ε)) := by
      rw [hℓ]; field_simp; ring
    rw [← hR, e]
    have hupl : 0 < u + ℓ := by positivity
    have hb : ε * (R + ℓ / 2) + ℓ / (2 * ε) ≤ u + ℓ := by
      rw [hε]
      rw [show ℓ / (u + ℓ) * (R + ℓ / 2) + ℓ / (2 * (ℓ / (u + ℓ))) =
          (2 * ℓ * R + ℓ ^ 2 + (u + ℓ) ^ 2) / (2 * (u + ℓ)) by field_simp]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
