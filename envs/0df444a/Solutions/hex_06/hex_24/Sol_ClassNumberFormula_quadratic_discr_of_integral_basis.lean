-- Prove2me | solution 1 for ClassNumberFormula.quadratic_discr_of_integral_basis
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T22:45:31.139182+00:00
-- url     : https://prove2.me/submissions/fc5ae7a2-e16e-4584-933d-b71e15209795

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField NumberField.InfinitePlace

private lemma discr_of_quad_basis {K : Type*} [Field K] [NumberField K]
    (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (hb0 : b 0 = 1) (t n : ℤ)
    (hα2 : (b 1) ^ 2 = (t : 𝓞 K) * b 1 - (n : 𝓞 K)) :
    discr K = t ^ 2 - 4 * n := by
  have hrank : Module.finrank ℤ (𝓞 K) = 2 := by
    simpa using Module.finrank_eq_card_basis b
  let α : 𝓞 K := b 1
  have htr1 : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = 2 := by
    rw [← (algebraMap ℤ (𝓞 K)).map_one, Algebra.trace_algebraMap, hrank]
    simp
  have htrα : Algebra.trace ℤ (𝓞 K) α = t := by
    rw [Algebra.trace_eq_matrix_trace b α]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply]
    change (b.repr (α * b 0)) 0 + (b.repr (α * b 1)) 1 = t
    rw [hb0, mul_one]
    have h0 : b.repr α 0 = 0 := by dsimp [α]; simp
    have h1_val : b.repr (α * α) 1 = t := by
      have ht_smul : (t : 𝓞 K) * α = t • α := by simp [Algebra.smul_def]
      rw [← sq, hα2, ht_smul, show (n : 𝓞 K) = n • b 0 by rw [hb0]; simp [Algebra.smul_def],
        map_sub, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        show b.repr α 1 = 1 from by dsimp [α]; simp, show b.repr (b 0) 1 = 0 by simp]
      simp
    rw [h0, h1_val, zero_add]
  have htrα2 : Algebra.trace ℤ (𝓞 K) (α ^ 2) = t ^ 2 - 2 * n := by
    have ht_smul : (t : 𝓞 K) * α = t • α := by simp [Algebra.smul_def]
    change Algebra.trace ℤ (𝓞 K) ((b 1) ^ 2) = t ^ 2 - 2 * n
    rw [hα2]
    change Algebra.trace ℤ (𝓞 K) ((t : 𝓞 K) * α - (n : 𝓞 K)) = t ^ 2 - 2 * n
    rw [ht_smul, map_sub, map_smul, htrα,
      show (n : 𝓞 K) = algebraMap ℤ (𝓞 K) n from rfl, Algebra.trace_algebraMap, hrank]
    simp
    ring
  rw [← NumberField.discr_eq_discr K b, Algebra.discr_def, Matrix.det_fin_two]
  change Algebra.trace ℤ (𝓞 K) (b 0 * b 0) * Algebra.trace ℤ (𝓞 K) (b 1 * b 1) -
    Algebra.trace ℤ (𝓞 K) (b 0 * b 1) * Algebra.trace ℤ (𝓞 K) (b 1 * b 0) = t ^ 2 - 4 * n
  have hα_def : b 1 = α := rfl
  simp only [hb0, hα_def, one_mul, mul_one, ← sq, one_pow]
  rw [htr1, htrα, htrα2]
  ring

theorem solution (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0)
    (hm1 : m ≠ 1) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    (hb0 : (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1)
    (hb1 : (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) =
      (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2
       else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) :
    discr (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (if m % 4 = 1 then m else 4 * m) := by
  let _ := hm
  let _ := hm0
  let _ := hm1
  let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (m : ℚ)
  let θ : AdjoinRoot P := AdjoinRoot.root P
  have hθ2 : θ ^ 2 = (m : AdjoinRoot P) := by
    have hev := AdjoinRoot.eval₂_root P
    dsimp [P] at hev
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
    have hm_of : (AdjoinRoot.of P) (m : ℚ) = (m : AdjoinRoot P) := by simp
    rw [hm_of] at hev
    exact sub_eq_zero.mp hev
  have hb0' : b 0 = 1 := Subtype.ext hb0
  by_cases hm4 : m % 4 = 1
  · rw [if_pos hm4] at hb1 ⊢
    let k : ℤ := (m - 1) / 4
    have hmk : m = 4 * k + 1 := by dsimp [k]; omega
    have hmkQ : (m : AdjoinRoot P) = 4 * (k : AdjoinRoot P) + 1 := by exact_mod_cast hmk
    have hα2 : (b 1) ^ 2 = ((1 : ℤ) : 𝓞 (AdjoinRoot P)) * b 1 - ((-k : ℤ) : 𝓞 (AdjoinRoot P)) := by
      apply Subtype.ext
      change ((b 1 : AdjoinRoot P) ^ 2) = (1 : AdjoinRoot P) * (b 1 : AdjoinRoot P) - ((-k : ℤ) : AdjoinRoot P)
      rw [hb1]
      dsimp [P, θ] at hθ2 ⊢
      calc ((1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2) ^ 2
          = (1 + 2 * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) +
              AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ^ 2) / 4 := by ring
        _ = (1 + 2 * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) +
              (4 * (k : AdjoinRoot P) + 1)) / 4 := by rw [hθ2, hmkQ]
        _ = 1 * ((1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2) -
              ((-k : ℤ) : AdjoinRoot P) := by push_cast; ring
    rw [discr_of_quad_basis b hb0' 1 (-k) hα2]
    linarith [hmk]
  · rw [if_neg hm4] at hb1 ⊢
    have hα2 : (b 1) ^ 2 = ((0 : ℤ) : 𝓞 (AdjoinRoot P)) * b 1 - ((-m : ℤ) : 𝓞 (AdjoinRoot P)) := by
      apply Subtype.ext
      change ((b 1 : AdjoinRoot P) ^ 2) = ((0 : ℤ) : AdjoinRoot P) * (b 1 : AdjoinRoot P) - ((-m : ℤ) : AdjoinRoot P)
      rw [hb1]
      dsimp [P, θ] at hθ2 ⊢
      rw [hθ2]
      push_cast
      ring
    rw [discr_of_quad_basis b hb0' 0 (-m) hα2]
    ring
