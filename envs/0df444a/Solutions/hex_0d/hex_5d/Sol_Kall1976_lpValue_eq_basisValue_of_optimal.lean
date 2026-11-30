-- Prove2me | solution 1 for Kall1976.lpValue_eq_basisValue_of_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:31:43.658257+00:00
-- url     : https://prove2.me/submissions/e6a493f0-66a1-4500-aa59-7f6511d4b6f6

import Definitions.hex_62.hex_77.Def_KallMayer_Recourse_LPValue

open Matrix

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (τ : Fin m → Fin n)
    (hdet : (A.submatrix id τ).det ≠ 0)
    (hprimal : ∀ i, 0 ≤ Matrix.mulVec (A.submatrix id τ)⁻¹ b i)
    (hdual : ∀ j, 0 ≤ c j - ∑ k, c (τ k) * ((A.submatrix id τ)⁻¹ * A) k j) :
    KallMayer.Recourse.LPValue A c b =
      ((dotProduct (fun k => c (τ k)) (Matrix.mulVec (A.submatrix id τ)⁻¹ b) : ℝ) : EReal) := by
  set B := A.submatrix id τ with hB
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  set y := B⁻¹ *ᵥ b with hy
  set cB : Fin m → ℝ := fun k => c (τ k) with hcB
  unfold KallMayer.Recourse.LPValue
  apply IsLeast.csInf_eq
  constructor
  · -- the basic solution
    refine ⟨fun j => ∑ k, if τ k = j then y k else 0, ?_, ?_, ?_⟩
    · intro j
      exact Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hprimal k])
    · have : B *ᵥ y = b := by
        rw [hy, mulVec_mulVec, mul_nonsing_inv B hBdet, one_mulVec]
      rw [← this]
      ext i
      simp only [mulVec, dotProduct, hB, submatrix_apply, id]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_ite_eq]
      simp
    · congr 1
      simp only [dotProduct, Finset.mul_sum, mul_ite, mul_zero, hcB]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_ite_eq]
      simp [mul_comm]
  · rintro r ⟨x, hx0, hx, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    -- u = cB B⁻¹
    set u := cB ᵥ* B⁻¹ with hu
    have hred : ∀ j, (u ᵥ* A) j ≤ c j := by
      intro j
      have h1 : (u ᵥ* A) j = ∑ k, c (τ k) * (B⁻¹ * A) k j := by
        rw [hu, vecMul_vecMul]; simp [vecMul, dotProduct, hcB]
      linarith [hdual j]
    calc cB ⬝ᵥ y = u ⬝ᵥ b := by rw [hy, dotProduct_mulVec]
      _ = u ⬝ᵥ (A *ᵥ x) := by rw [hx]
      _ = (u ᵥ* A) ⬝ᵥ x := dotProduct_mulVec _ _ _
      _ ≤ c ⬝ᵥ x := by
        simp only [dotProduct]
        exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hred j) (hx0 j))

