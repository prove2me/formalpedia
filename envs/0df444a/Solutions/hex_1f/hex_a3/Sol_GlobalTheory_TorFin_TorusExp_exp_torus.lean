-- Prove2me | solution 1 for GlobalTheory.TorFin.TorusExp.exp_torus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:31.439559+00:00
-- url     : https://prove2.me/submissions/60ed2e45-8b87-47d6-a552-ef1ba4914b78

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjection
import Theorems.hex_e7.hex_ea.Thm_GlobalTheory_TorFin_TorusExp_dot_swap
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_TorFin_TorusExp_exp_smul_idem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.TorusExp
variable {n : ℕ}
theorem solution (n : ℕ) (J : Matrix (Fin n) (Fin n) ℂ) (hJ : Jᴴ = J) (x y : Fin n → ℂ)
    (hx : (star x ᵥ* J) ⬝ᵥ x = 0) (hy : (star y ᵥ* J) ⬝ᵥ y = 0) (hxy : (star x ᵥ* J) ⬝ᵥ y = 1) (ζ : ℂ) :
    IsSkew J (ζ • projL J x y - star ζ • projL J y x) ∧
      NormedSpace.exp (ζ • projL J x y - star ζ • projL J y x) = torMat J x y (Complex.exp ζ) := by
  have hyx : (star y ᵥ* J) ⬝ᵥ x = 1 := by rw [dot_swap hJ, hxy, star_one]
  have pp : projL J x y * projL J x y = projL J x y := by
    simp only [projL, vecMulVec_mul_vecMulVec, hyx, one_smul]
  have qq : projL J y x * projL J y x = projL J y x := by
    simp only [projL, vecMulVec_mul_vecMulVec, hxy, one_smul]
  have pq : projL J x y * projL J y x = 0 := by
    simp only [projL, vecMulVec_mul_vecMulVec, hy, zero_smul]
    ext i j; simp [vecMulVec]
  have qp : projL J y x * projL J x y = 0 := by
    simp only [projL, vecMulVec_mul_vecMulVec, hx, zero_smul]
    ext i j; simp [vecMulVec]
  have hs : ∀ u v : Fin n → ℂ, (projL J u v)ᴴ * J = J * projL J v u := by
    intro u v
    simp only [projL, conjTranspose_vecMulVec, vecMulVec_mul, mul_vecMulVec, star_vecMul, hJ, star_star]
  refine ⟨?_, ?_⟩
  · unfold IsSkew
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, star_star, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, hs, hs, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
    abel
  · rw [sub_eq_add_neg, ← neg_smul, Matrix.exp_add_of_commute, exp_smul_idem pp, exp_smul_idem qq]
    · have he : (star (Complex.exp ζ))⁻¹ = Complex.exp (-star ζ) := by
        change (starRingEnd ℂ (Complex.exp ζ))⁻¹ = Complex.exp (-(starRingEnd ℂ ζ))
        rw [← Complex.exp_conj, Complex.exp_neg]
      rw [torMat, he, add_mul, mul_add, mul_add, mul_one, one_mul, smul_mul_smul_comm, pq, smul_zero, add_zero]
      simp only [mul_one]
      abel
    · show Commute _ _
      simp only [Commute, SemiconjBy, smul_mul_smul_comm, pq, qp, smul_zero]
