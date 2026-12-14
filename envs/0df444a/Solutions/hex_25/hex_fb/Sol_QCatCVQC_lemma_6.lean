-- Prove2me | solution 1 for QCatCVQC.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:03:09.083612+00:00
-- url     : https://prove2.me/submissions/534961d8-90a8-4b9d-baa7-7526498db1d3

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC

namespace P2M_25fb5999

lemma sum_bits2 {M : Type*} [AddCommMonoid M] (f : Bits 2 → M) :
    ∑ y, f y = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
  simp [Fintype.sum_prod_type, finTwoArrowEquiv]
  abel

lemma bits2_eq (y : Bits 2) : y = ![y 0, y 1] := by
  ext i; fin_cases i <;> rfl

lemma bits2_forall2 {p : Bits 2 → Bits 2 → Prop}
    (h : ∀ a b c d : Bool, p ![a, b] ![c, d]) : ∀ y y', p y y' := by
  intro y y'
  have := h (y 0) (y 1) (y' 0) (y' 1)
  rwa [← bits2_eq y, ← bits2_eq y'] at this

lemma mat_ext {A B : Matrix (Bits 2) (Bits 2) ℂ}
    (h : ∀ a b c d : Bool, A ![a, b] ![c, d] = B ![a, b] ![c, d]) : A = B := by
  ext y y'
  exact bits2_forall2 (p := fun y y' => A y y' = B y y') h y y'

lemma kr2_apply (A B : Matrix Bool Bool ℂ) (a b c d : Bool) :
    kr2 A B ![a, b] ![c, d] = A a c * B b d := rfl

lemma kr2_mul (A B C D : Matrix Bool Bool ℂ) : kr2 A B * kr2 C D = kr2 (A * C) (B * D) := by
  apply mat_ext; intro a b c d
  simp only [Matrix.mul_apply, sum_bits2, kr2_apply, Fintype.sum_bool]
  ring

lemma trace_kr2 (A B : Matrix Bool Bool ℂ) : (kr2 A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, sum_bits2, kr2_apply, Fintype.sum_bool]
  ring

lemma pauliMat_two (P : Fin 2 → Pauli1) : pauliMat P = kr2 (P 0).mat (P 1).mat := by
  ext y y'
  simp [pauliMat, kr2, Fin.prod_univ_two]

lemma sqrt2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; positivity

lemma exp_pi4 : Complex.exp (Real.pi / 4 * Complex.I) =
    1 / (Real.sqrt 2 : ℂ) + Complex.I * (1 / (Real.sqrt 2 : ℂ)) := by
  rw [Complex.exp_mul_I]
  have : ((Real.pi : ℂ) / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 := sqrt2_mul
  have h0 := sqrt2_ne
  push_cast
  field_simp
  linear_combination (1 + Complex.I) * h2

lemma part_T : matT = matAT + Complex.I • matBT := by
  ext a b
  cases a <;> cases b <;> simp [matT, matAT, matBT, Matrix.diagonal, exp_pi4]

lemma part_real : IsRealMat (kr2 matAT 1 + kr2 matBT matJ) := by
  unfold IsRealMat
  apply bits2_forall2
  intro a b c d
  simp only [Matrix.add_apply, kr2_apply]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [matAT, matBT, matJ]

lemma part_orth : (kr2 matAT 1 + kr2 matBT matJ)ᵀ * (kr2 matAT 1 + kr2 matBT matJ) = 1 := by
  apply mat_ext
  intro a b c d
  simp only [Matrix.mul_apply, sum_bits2, Matrix.transpose_apply, Matrix.add_apply, kr2_apply]
  have h2 := sqrt2_mul
  have h0 := sqrt2_ne
  cases a <;> cases b <;> cases c <;> cases d <;> simp [matAT, matBT, matJ] <;>
    field_simp <;> linear_combination -h2

lemma part_prod : CH2 * CZ2 = kr2 matAT 1 + kr2 matBT matJ := by
  apply mat_ext
  intro a b c d
  simp only [Matrix.mul_apply, sum_bits2, Matrix.add_apply, CH2, CZ2, kr2_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [matAT, matBT, matJ, matH, matZ, proj, ket, Matrix.vecMulVec]
  ring

lemma part_YH : YFree CH2 := by
  intro P ⟨k, hk⟩
  have hk' : P 0 = .Y ∨ P 1 = .Y := by fin_cases k <;> simp_all
  unfold pauliCoeff
  rw [pauliMat_two, CH2, mul_add, kr2_mul, kr2_mul, Matrix.trace_add, trace_kr2, trace_kr2]
  rcases hk' with h | h <;> rw [h] <;>
    simp [Pauli1.mat, matY, matH, proj, ket, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec]

lemma part_YZ : YFree CZ2 := by
  intro P ⟨k, hk⟩
  have hk' : P 0 = .Y ∨ P 1 = .Y := by fin_cases k <;> simp_all
  unfold pauliCoeff
  rw [pauliMat_two, CZ2, mul_add, kr2_mul, kr2_mul, Matrix.trace_add, trace_kr2, trace_kr2]
  rcases hk' with h | h <;> rw [h] <;>
    simp [Pauli1.mat, matY, matZ, proj, ket, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec]

lemma part_CH : CH2 = (1 / 2 : ℂ) • (kr2 1 1 + kr2 matZ 1) +
    (1 / (2 * Real.sqrt 2) : ℂ) • (kr2 1 matX + kr2 1 matZ - kr2 matZ matX - kr2 matZ matZ) := by
  apply mat_ext
  intro a b c d
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, CH2, kr2_apply]
  have h0 := sqrt2_ne
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [matX, matZ, matH, proj, ket, Matrix.vecMulVec] <;> field_simp <;> ring

lemma part_CZ : CZ2 = (1 / 2 : ℂ) • (kr2 1 1 + kr2 matZ 1 + kr2 1 matZ - kr2 matZ matZ) := by
  apply mat_ext
  intro a b c d
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, CZ2, kr2_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [matZ, proj, ket, Matrix.vecMulVec] <;> ring

end P2M_25fb5999

theorem solution :
    matT = matAT + Complex.I • matBT ∧
    (IsRealMat (kr2 matAT 1 + kr2 matBT matJ) ∧
      (kr2 matAT 1 + kr2 matBT matJ)ᵀ * (kr2 matAT 1 + kr2 matBT matJ) = 1) ∧
    CH2 * CZ2 = kr2 matAT 1 + kr2 matBT matJ ∧
    (YFree CH2 ∧ YFree CZ2 ∧
      CH2 = (1 / 2 : ℂ) • (kr2 1 1 + kr2 matZ 1) +
        (1 / (2 * Real.sqrt 2) : ℂ) • (kr2 1 matX + kr2 1 matZ - kr2 matZ matX - kr2 matZ matZ) ∧
      CZ2 = (1 / 2 : ℂ) • (kr2 1 1 + kr2 matZ 1 + kr2 1 matZ - kr2 matZ matZ)) :=
  ⟨P2M_25fb5999.part_T, ⟨P2M_25fb5999.part_real, P2M_25fb5999.part_orth⟩,
    P2M_25fb5999.part_prod, ⟨P2M_25fb5999.part_YH, P2M_25fb5999.part_YZ,
      P2M_25fb5999.part_CH, P2M_25fb5999.part_CZ⟩⟩
