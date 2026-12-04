-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P13.alternating_tensor_identity_two_by_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:18:38.53708+00:00
-- url     : https://prove2.me/submissions/3309d454-2743-452a-be60-47cdb3310811

import Definitions.hex_50.hex_0d.Def_QAlgorithms_Papers_Independent_Extend50_P13

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable

open Equiv in
theorem det4_eq (f : Fin 4 → Fin 4 → ℂ) :
    ∑ pi : Perm (Fin 4), (((Perm.sign pi : ℤˣ) : ℤ) : ℂ) * (f 0 (pi 0) * f 1 (pi 1) * (f 2 (pi 2) * f 3 (pi 3)))
      = f 0 0 *
        (f 1 1 * (f 2 2 * f 3 3 - f 3 2 * f 2 3) -
          f 2 1 * (f 1 2 * f 3 3 - f 3 2 * f 1 3) + f 3 1 * (f 1 2 * f 2 3 - f 2 2 * f 1 3)) -
        f 1 0 * (f 0 1 * (f 2 2 * f 3 3 - f 3 2 * f 2 3) -
              f 2 1 * (f 0 2 * f 3 3 - f 3 2 * f 0 3) + f 3 1 * (f 0 2 * f 2 3 - f 2 2 * f 0 3)) +
        f 2 0 * (f 0 1 * (f 1 2 * f 3 3 - f 3 2 * f 1 3) -
              f 1 1 * (f 0 2 * f 3 3 - f 3 2 * f 0 3) + f 3 1 * (f 0 2 * f 1 3 - f 1 2 * f 0 3)) -
        f 3 0 * (f 0 1 * (f 1 2 * f 2 3 - f 2 2 * f 1 3) -
              f 1 1 * (f 0 2 * f 2 3 - f 2 2 * f 0 3) + f 2 1 * (f 0 2 * f 1 3 - f 1 2 * f 0 3)) := by
  have h : ∑ pi : Perm (Fin 4), (((Perm.sign pi : ℤˣ) : ℤ) : ℂ) *
      (f 0 (pi 0) * f 1 (pi 1) * (f 2 (pi 2) * f 3 (pi 3))) = (Matrix.of fun s r => f r s).det := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun pi _ => ?_
    simp [Fin.prod_univ_four, mul_assoc]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

open Equiv in
theorem entry_eq (X : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (i j k l : Fin 2) :
    ∑ pi : Perm (Fin 4), (((Perm.sign pi : ℤˣ) : ℤ) : ℂ) *
      ((∑ a, X (pi 0) i a * X (pi 1) a j) * (∑ b, X (pi 2) k b * X (pi 3) b l)) = 0 := by
  have h : ∀ a b : Fin 2, ∑ pi : Perm (Fin 4), (((Perm.sign pi : ℤˣ) : ℤ) : ℂ) *
      (X (pi 0) i a * X (pi 1) a j * (X (pi 2) k b * X (pi 3) b l)) = (X 0 i a) *
        ((X 1 a j) * ((X 2 k b) * (X 3 b l) - (X 2 b l) * (X 3 k b)) -
          (X 1 k b) * ((X 2 a j) * (X 3 b l) - (X 2 b l) * (X 3 a j)) + (X 1 b l) * ((X 2 a j) * (X 3 k b) - (X 2 k b) * (X 3 a j))) -
        (X 0 a j) * ((X 1 i a) * ((X 2 k b) * (X 3 b l) - (X 2 b l) * (X 3 k b)) -
              (X 1 k b) * ((X 2 i a) * (X 3 b l) - (X 2 b l) * (X 3 i a)) + (X 1 b l) * ((X 2 i a) * (X 3 k b) - (X 2 k b) * (X 3 i a))) +
        (X 0 k b) * ((X 1 i a) * ((X 2 a j) * (X 3 b l) - (X 2 b l) * (X 3 a j)) -
              (X 1 a j) * ((X 2 i a) * (X 3 b l) - (X 2 b l) * (X 3 i a)) + (X 1 b l) * ((X 2 i a) * (X 3 a j) - (X 2 a j) * (X 3 i a))) -
        (X 0 b l) * ((X 1 i a) * ((X 2 a j) * (X 3 k b) - (X 2 k b) * (X 3 a j)) -
              (X 1 a j) * ((X 2 i a) * (X 3 k b) - (X 2 k b) * (X 3 i a)) + (X 1 k b) * ((X 2 i a) * (X 3 a j) - (X 2 a j) * (X 3 i a))) := fun a b =>
    det4_eq ![fun s => X s i a, fun s => X s a j, fun s => X s k b, fun s => X s b l]
  calc _ = ∑ b : Fin 2, ∑ a : Fin 2, ∑ pi : Perm (Fin 4), (((Perm.sign pi : ℤˣ) : ℤ) : ℂ) *
        (X (pi 0) i a * X (pi 1) a j * (X (pi 2) k b * X (pi 3) b l)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = 0 := by
        simp only [h, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
        all_goals (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring)

open Equiv in
theorem solution (X : Fin 4 → (Matrix (Fin 2) (Fin 2) ℂ)) :
    (∑ pi : Equiv.Perm (Fin 4), (((Equiv.Perm.sign pi : ℤˣ) : ℤ) : ℂ) •
      Matrix.kronecker (X (pi 0)*X (pi 1)) (X (pi 2)*X (pi 3))) = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simpa [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.mul_apply] using entry_eq X i j k l

end
