-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P84.nonprojectiveMeasurementExample
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:59:41.585552+00:00
-- url     : https://prove2.me/submissions/a6d58484-2540-4b45-8f0d-3afc2767d389

import Definitions.hex_03.hex_a5.Def_QAlgorithms_Papers_Independent_Intakethird100_P84

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P84

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Renew46.P35 (traceAdjoint)

open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryPower marginalAB)

lemma psd_aux (p q : ℝ) (z : ℂ) (hp : 0 < p) (hz : ‖z‖ ^ 2 ≤ p * q) :
    (!![0, 0, 0; 0, (p : ℂ), z; 0, conj z, (q : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ).PosSemidef := by
  have hq : 0 ≤ q - ‖z‖ ^ 2 / p := by
    rw [sub_nonneg, div_le_iff₀ hp]; linarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro a
    have key : star a ⬝ᵥ (!![0, 0, 0; 0, (p : ℂ), z; 0, conj z, (q : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ a
        = (p : ℂ) * (star (a 1 + z / p * a 2) * (a 1 + z / p * a 2))
          + ((q - ‖z‖ ^ 2 / p : ℝ) : ℂ) * (star (a 2) * a 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      have hzz : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      field_simp
      linear_combination (a 2 * conj (a 2)) * hzz
    rw [key]
    refine add_nonneg (mul_nonneg ?_ (star_mul_self_nonneg _)) (mul_nonneg ?_ (star_mul_self_nonneg _))
    · exact_mod_cast hp.le
    · exact_mod_cast hq

theorem solution (mu x : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1 / 2) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      IsPOVM (exampleEffects x z) ∧
      qRelEntropy
        (measurementDensity (exampleEffects x z) (petzExampleDensity mu))
        (measurementDensity (exampleEffects x z) exampleReference) =
      qRelEntropy (petzExampleDensity mu) exampleReference := by
  refine ⟨min x (1 - x), lt_min hx0 (by linarith), fun z hz => ⟨?_, ?_⟩⟩
  · have hm : min x (1 - x) ^ 2 ≤ x * (1 - x) := by
      rcases le_total x (1 - x) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hz2 : ‖z‖ ^ 2 ≤ x * (1 - x) := by
      have h0 : ‖z‖ ≤ min x (1 - x) := hz.le
      have := norm_nonneg z
      nlinarith
    refine ⟨?_, ?_⟩
    · intro o
      fin_cases o
      · have h := Matrix.PosSemidef.diagonal (d := (![1, 0, 0] : Fin 3 → ℂ)) (by intro i; fin_cases i <;> simp)
        simpa [exampleEffects] using h
      · simpa [exampleEffects] using psd_aux x (1 - x) z hx0 hz2
      · have := psd_aux (1 - x) x (-z) (by linarith) (by simpa [mul_comm] using hz2)
        simpa [exampleEffects] using this
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [exampleEffects, Fin.sum_univ_three]
  · have h1 : measurementDensity (exampleEffects x z) (petzExampleDensity mu) = petzExampleDensity mu := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [measurementDensity, effectProb, exampleEffects, petzExampleDensity, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
    have h2 : measurementDensity (exampleEffects x z) exampleReference = exampleReference := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [measurementDensity, effectProb, exampleEffects, exampleReference, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
    rw [h1, h2]

end
