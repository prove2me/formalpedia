-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.projected_affine_pauli_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:59.773254+00:00
-- url     : https://prove2.me/submissions/c7add4c3-1442-4872-b999-f15a3c9978b2

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_04.hex_46.Thm_QuantumOnePCA369_PauliPCA_affine_pauli_completed_square
open Matrix
namespace QuantumOnePCA369.PauliPCA.CVaux
open QuantumOnePCA369.PauliPCA
lemma bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (x i)
lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, I_pow_mod, pow_add]
lemma iPow_mul_neg (a : ZMod 4) : iPow a * iPow (-a) = 1 := by
  rw [← iPow_add, add_neg_cancel]; simp [iPow]
lemma star_iPow (a : ZMod 4) : star (iPow a) = iPow (-a) := by
  have h1 : iPow a * star (iPow a) = 1 := by
    have : ‖iPow a‖ = 1 := by simp [iPow]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]; simp
  have h2 := iPow_mul_neg a
  have hne : iPow a ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)
lemma star_sgn (b : ZMod 2) : star (sgn b) = sgn b := by
  simp [sgn]
theorem projected_convolution {n k : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.IsSymm)
    (c x : Bits n) (U : Matrix (Bits n) (Fin k) ℂ) :
    Uᴴ * pauli x (A *ᵥ x + c) * U =
      iPow (dot4 x (A *ᵥ x + c) - quad4 A x) •
        ∑ y : Bits n, vecMulVec (iPow (quad4 A y) • (Uᴴ *ᵥ Pi.single y 1))
          (star ((iPow (quad4 A (x + y)) * sgn (dot2 (x + y) c)) • (Uᴴ *ᵥ Pi.single (x + y) 1))) := by
  have hentry : ∀ (p q : Bits n) (a b : Fin k),
      (Uᴴ * vecMulVec (Pi.single p (1:ℂ)) (Pi.single q 1) * U) a b = star (U p a) * U q b := by
    intro p q a b
    simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, conjTranspose_apply]
  have hcol : ∀ (w : Bits n) (j : Fin k), (Uᴴ *ᵥ Pi.single w (1 : ℂ)) j = star (U w j) := by
    intro w j; simp [mulVec, dotProduct, Pi.single_apply, conjTranspose_apply]
  rw [affine_pauli_completed_square A hA c x, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    hentry]
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hyx : y + x + x = y := by rw [add_assoc, bits_add_self, add_zero]
  have hxyx : x + (y + x) = y := by rw [add_comm x (y + x), hyx]
  simp only [Equiv.coe_addRight, hyx, hxyx, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    hcol, star_mul', star_star, star_iPow, star_sgn]
  rw [add_comm x y]
  ring
end QuantumOnePCA369.PauliPCA.CVaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n k : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ (c x : Bits n) (U : Matrix (Bits n) (Fin k) ℂ), Uᴴ * pauli x (A *ᵥ x + c) * U = iPow (dot4 x (A *ᵥ x + c) - quad4 A x) • ∑ y : Bits n, vecMulVec (iPow (quad4 A y) • (Uᴴ *ᵥ Pi.single y 1)) (star ((iPow (quad4 A (x + y)) * sgn (dot2 (x + y) c)) • (Uᴴ *ᵥ Pi.single (x + y) 1))) := by
  intro n k A hA c x U
  exact QuantumOnePCA369.PauliPCA.CVaux.projected_convolution A hA c x U
