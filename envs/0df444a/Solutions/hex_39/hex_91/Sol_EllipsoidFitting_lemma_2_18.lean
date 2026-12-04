-- Prove2me | solution 1 for EllipsoidFitting.lemma_2_18
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:41:16.250379+00:00
-- url     : https://prove2.me/submissions/297b1544-cbc1-487a-b9cc-d909491d9a61

import Mathlib
import Definitions.hex_b5.hex_30.Def_EllipsoidFitting_scalarR


open Matrix EllipsoidFitting

lemma ef218_offdiag {d : ℕ} (x y : Fin d → ℝ) :
    (∑ a, ∑ b, if a = b then (0 : ℝ) else x a * x b * y a * y b) =
      (x ⬝ᵥ y) ^ 2 - ∑ a, x a ^ 2 * y a ^ 2 := by
  have h : ∀ a b : Fin d, (if a = b then (0 : ℝ) else x a * x b * y a * y b) =
      x a * x b * y a * y b - if a = b then x a ^ 2 * y a ^ 2 else 0 := by
    intro a b; split_ifs with hab
    · subst hab; ring
    · ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [dotProduct, sq, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma ef218_gram {m d : ℕ} (v : Fin m → Fin d → ℝ) : gram v = matA v + matB v := by
  ext i j
  have heta : ∀ k, eta v k = v k ⬝ᵥ v k - 1 := fun k => by
    simp [eta, constraintMap]
  simp only [EllipsoidFitting.gram, matA, matB, Malpha, Mbeta, MD, Matrix.add_apply, Matrix.smul_apply,
    one_apply, of_apply, vecMulVec_apply, heta, smul_eq_mul]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases h : i = j <;> simp [h, dotProduct]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  by_cases h : i = j
  · subst h; simp only [if_true]; field_simp; ring
  · simp only [h, if_false, ef218_offdiag]
    have hb : ∀ a, (v i a ^ 2 - 1 / (d : ℝ)) * (v j a ^ 2 - 1 / (d : ℝ)) =
        v i a ^ 2 * v j a ^ 2 - (1 / (d : ℝ)) * v i a ^ 2 - (1 / (d : ℝ)) * v j a ^ 2 +
          1 / (d : ℝ) ^ 2 := fun a => by ring
    simp only [hb, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [dotProduct, sq]
    field_simp
    ring

lemma ef218_symm {m d : ℕ} (v : Fin m → Fin d → ℝ) : (matA v)ᵀ = matA v := by
  ext i j
  simp only [matA, Malpha, Mbeta, MD, transpose_apply, Matrix.add_apply, Matrix.smul_apply, one_apply, of_apply]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun e => h e.symm
    simp only [h, h', if_false]
    congr 2
    · congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      ring

lemma ef218_key {m : ℕ} (A Ai : Matrix (Fin m) (Fin m) ℝ) (hA : A * Ai = 1)
    (e η : Fin m → ℝ) (d r s u : ℝ) (hd : d ≠ 0)
    (hr : e ⬝ᵥ (Ai *ᵥ e) = r * d) (hs : η ⬝ᵥ (Ai *ᵥ e) = (s - 1) * d)
    (hs' : e ⬝ᵥ (Ai *ᵥ η) = (s - 1) * d) (hu : η ⬝ᵥ (Ai *ᵥ η) = (u + 1) * d)
    (h : s ^ 2 - r * u ≠ 0) :
    (A + ((1 / d) • vecMulVec e e + (1 / d) • (vecMulVec e η + vecMulVec η e))) *
      (Ai + (1 / (s ^ 2 - r * u)) •
        (Ai * ((u / d) • vecMulVec e e - (s / d) • (vecMulVec η e + vecMulVec e η) +
          (r / d) • vecMulVec η η) * Ai)) = 1 := by
  have hAv : ∀ x, A *ᵥ (Ai *ᵥ x) = x := fun x => by rw [mulVec_mulVec, hA, one_mulVec]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, hA]
  simp only [add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, hAv, hr, hs, hs', hu]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply,
    Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  field_simp
  ring

theorem solution {m d : ℕ} (v : Fin m → Fin d → ℝ) (hA : IsUnit (matA v).det)
    (hsru : scalarS v ^ 2 - scalarR v * scalarU v ≠ 0) :
    IsUnit (gram v).det ∧
      (gram v)⁻¹ = (matA v)⁻¹ + (1 / (scalarS v ^ 2 - scalarR v * scalarU v)) •
        ((matA v)⁻¹ *
          ((scalarU v / (d : ℝ)) • vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) -
            (scalarS v / (d : ℝ)) •
              (vecMulVec (eta v) (fun _ => (1 : ℝ)) + vecMulVec (fun _ => (1 : ℝ)) (eta v)) +
            (scalarR v / (d : ℝ)) • vecMulVec (eta v) (eta v)) *
          (matA v)⁻¹) := by
  have hgram := ef218_gram v
  set e : Fin m → ℝ := fun _ => 1 with he
  rcases eq_or_ne d 0 with rfl | hd
  · have hB : matB v = 0 := by simp [matB]
    rw [hB, add_zero] at hgram
    rw [hgram]
    refine ⟨hA, ?_⟩
    simp
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  set A := matA v with hAdef
  have hAAi : A * A⁻¹ = 1 := mul_nonsing_inv _ hA
  have hsym : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAdef, ef218_symm]
  have hr : e ⬝ᵥ (A⁻¹ *ᵥ e) = scalarR v * d := by
    simp only [scalarR, hAdef, he]; field_simp
  have hs : eta v ⬝ᵥ (A⁻¹ *ᵥ e) = (scalarS v - 1) * d := by
    simp only [scalarS, hAdef, he]; field_simp; ring
  have hs' : e ⬝ᵥ (A⁻¹ *ᵥ eta v) = (scalarS v - 1) * d := by
    rw [← hs, dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have hu : eta v ⬝ᵥ (A⁻¹ *ᵥ eta v) = (scalarU v + 1) * d := by
    simp only [scalarU, hAdef]; field_simp; ring
  have hBdef : matB v = (1 / (d : ℝ)) • vecMulVec e e +
      (1 / (d : ℝ)) • (vecMulVec e (eta v) + vecMulVec (eta v) e) := by
    simp only [matB, he]
    congr 2
    ext i j
    simp [vecMulVec_apply]
  have hX := ef218_key A A⁻¹ hAAi e (eta v) d (scalarR v) (scalarS v) (scalarU v) hd' hr hs hs' hu hsru
  rw [← hBdef, ← hgram] at hX
  exact ⟨Matrix.isUnit_det_of_right_inverse hX, Matrix.inv_eq_right_inv hX⟩
