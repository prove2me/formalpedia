-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_hermitian_involution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:07:54.794943+00:00
-- url     : https://prove2.me/submissions/e6b5b83f-b2a6-4796-84e8-09ceb1e8cc38

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_f8.hex_99.Thm_QuantumOnePCA369_PauliPCA_pauli_basis_action
open Matrix
namespace QuantumOnePCA369.PauliPCA.PHaux
open QuantumOnePCA369.PauliPCA
lemma bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (x i)
lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, I_pow_mod, pow_add]
lemma iPow_zero : iPow 0 = 1 := by simp [iPow]
lemma iPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    iPow (∑ i ∈ s, f i) = ∏ i ∈ s, iPow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, iPow_add, ih]
theorem sgn_add' (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    simp [sgn, h11, show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem prod_sgn {ι : Type*} (S : Finset ι) (c : ι → ZMod 2) :
    ∏ j ∈ S, sgn (c j) = sgn (∑ j ∈ S, c j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn, show (0 : ZMod 2).val = 0 from rfl]
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, sgn_add']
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
lemma two_bit2 (a b : ZMod 2) :
    iPow (2 * ((a.val : ZMod 4) * (b.val : ZMod 4))) = sgn (a * b) := by
  have hv : (2 * ((a.val : ZMod 4) * (b.val : ZMod 4))).val = 2 * (a * b).val := by
    revert a b; decide
  unfold iPow sgn
  rw [hv, pow_mul, Complex.I_sq]
lemma iPow_two_dot4 {n : ℕ} (x z : Bits n) : iPow (2 * dot4 x z) = sgn (dot2 x z) := by
  unfold dot4 dot2
  rw [Finset.mul_sum, iPow_sum, ← prod_sgn]
  exact Finset.prod_congr rfl fun j _ => two_bit2 _ _
lemma sgn_mul_self (b : ZMod 2) : sgn b * sgn b = 1 := by
  rw [← sgn_add', CharTwo.add_self_eq_zero]; simp [sgn]
lemma dot2_comm {n : ℕ} (x z : Bits n) : dot2 z x = dot2 x z := by
  unfold dot2; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
lemma dot2_add {n : ℕ} (z a b : Bits n) : dot2 z (a + b) = dot2 z a + dot2 z b := by
  unfold dot2; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by
    simp [Pi.add_apply, mul_add]
lemma pauli_entry {n : ℕ} (x z a b : Bits n) :
    pauli x z a b = if a = b + x then iPow (dot4 x z) * sgn (dot2 z b) else 0 := by
  have h := congrFun (pauli_basis_action x z b) a
  have hcol : (pauli x z *ᵥ Pi.single b (1 : ℂ)) a = pauli x z a b := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hcol] at h
  rw [h]
  simp [Pi.single_apply]
theorem pauli_herm_inv {n : ℕ} (x z : Bits n) :
    (pauli x z)ᴴ = pauli x z ∧ pauli x z * pauli x z = 1 := by
  have hsq : iPow (dot4 x z) * iPow (dot4 x z) = sgn (dot2 x z) := by
    rw [← iPow_add, ← two_mul, iPow_two_dot4]
  have hst : star (iPow (dot4 x z)) = iPow (dot4 x z) * sgn (dot2 x z) := by
    rw [star_iPow, ← iPow_two_dot4, ← iPow_add]
    congr 1
    have h4 : (4 : ZMod 4) = 0 := rfl
    linear_combination (-(dot4 x z)) * h4
  have hxx := bits_add_self x
  constructor
  · ext a b
    rw [conjTranspose_apply, pauli_entry, pauli_entry]
    by_cases hab : a = b + x
    · have hba : b = a + x := by rw [hab, add_assoc, hxx, add_zero]
      rw [if_pos hba, if_pos hab, star_mul', hst, star_sgn, hba, dot2_add, sgn_add', dot2_comm x z]
      ring
    · have hba : ¬ b = a + x := by
        intro h; apply hab; rw [h, add_assoc, hxx, add_zero]
      rw [if_neg hba, if_neg hab, star_zero]
  · ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (b + x)]
    · rw [pauli_entry, pauli_entry, if_pos rfl,
        show b + x + x = b from by rw [add_assoc, hxx, add_zero]]
      split_ifs with hab
      · subst hab
        rw [dot2_add, sgn_add']
        calc iPow (dot4 x z) * (sgn (dot2 z a) * sgn (dot2 z x)) * (iPow (dot4 x z) * sgn (dot2 z a))
            = (iPow (dot4 x z) * iPow (dot4 x z)) * (sgn (dot2 z a) * sgn (dot2 z a)) *
                sgn (dot2 z x) := by ring
          _ = 1 := by rw [hsq, sgn_mul_self, dot2_comm x z, mul_one, sgn_mul_self]
      · rw [zero_mul]
    · intro m _ hm
      rw [pauli_entry x z m b, if_neg hm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
end QuantumOnePCA369.PauliPCA.PHaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (x z : Bits n), (pauli x z)ᴴ = pauli x z ∧ pauli x z * pauli x z = 1 := by
  intro n x z
  exact QuantumOnePCA369.PauliPCA.PHaux.pauli_herm_inv x z
