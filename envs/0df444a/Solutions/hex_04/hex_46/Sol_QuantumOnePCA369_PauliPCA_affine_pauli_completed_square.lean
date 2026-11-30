-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.affine_pauli_completed_square
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:59.971838+00:00
-- url     : https://prove2.me/submissions/6c404741-d833-4053-822c-f761ef0ed798

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_fd.hex_a2.Thm_QuantumOnePCA369_PauliPCA_pauli_signed_permutation_expansion
import Theorems.hex_9d.hex_1c.Thm_QuantumOnePCA369_PauliPCA_quad_form_mod4_add
open Matrix
namespace QuantumOnePCA369.PauliPCA.SQaux
open QuantumOnePCA369.PauliPCA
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
lemma two_bit3 (a b c : ZMod 2) :
    iPow (2 * ((a.val : ZMod 4) * (b.val : ZMod 4) * (c.val : ZMod 4))) = sgn (a * b * c) := by
  have hv : (2 * ((a.val : ZMod 4) * (b.val : ZMod 4) * (c.val : ZMod 4))).val = 2 * (a * b * c).val := by
    revert a b c; decide
  unfold iPow sgn
  rw [hv, pow_mul, Complex.I_sq]
lemma iPow_two_S {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (x y : Bits m) :
    iPow (2 * ∑ i, ∑ j, ((x i).val * (A i j).val * (y j).val : ZMod 4)) =
      sgn (∑ i, ∑ j, x i * A i j * y j) := by
  rw [Finset.mul_sum, iPow_sum, ← prod_sgn]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, iPow_sum, ← prod_sgn]
  exact Finset.prod_congr rfl fun j _ => two_bit3 _ _ _
lemma dot2_affine {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (hA : A.IsSymm) (x y c : Bits m) :
    dot2 (A *ᵥ x + c) y = (∑ i, ∑ j, x i * A i j * y j) + dot2 y c := by
  unfold dot2
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mulVec, dotProduct, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply i j]; ring
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
theorem completed_square {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.IsSymm)
    (c x : Bits n) :
    pauli x (A *ᵥ x + c) =
      iPow (dot4 x (A *ᵥ x + c) - quad4 A x) •
        ∑ y : Bits n, (iPow (quad4 A (x + y)) * iPow (-quad4 A y) * sgn (dot2 y c)) •
          vecMulVec (Pi.single (y + x) (1 : ℂ)) (Pi.single y (1 : ℂ)) := by
  rw [pauli_signed_permutation_expansion x (A *ᵥ x + c), Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul]
  congr 1
  rw [quad_form_mod4_add A hA x y, dot2_affine A hA x y c, sgn_add']
  have e : iPow (dot4 x (A *ᵥ x + c) - quad4 A x) *
      iPow (quad4 A x + quad4 A y + 2 * ∑ i, ∑ j, ((x i).val * (A i j).val * (y j).val : ZMod 4)) *
      iPow (-quad4 A y) = iPow (dot4 x (A *ᵥ x + c)) * sgn (∑ i, ∑ j, x i * A i j * y j) := by
    rw [← iPow_add, ← iPow_add, ← iPow_two_S, ← iPow_add]
    congr 1
    ring
  calc iPow (dot4 x (A *ᵥ x + c)) * (sgn (∑ i, ∑ j, x i * A i j * y j) * sgn (dot2 y c))
      = (iPow (dot4 x (A *ᵥ x + c) - quad4 A x) *
          iPow (quad4 A x + quad4 A y + 2 * ∑ i, ∑ j, ((x i).val * (A i j).val * (y j).val : ZMod 4)) *
          iPow (-quad4 A y)) * sgn (dot2 y c) := by rw [e]; ring
    _ = _ := by ring
end QuantumOnePCA369.PauliPCA.SQaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ (c x : Bits n), pauli x (A *ᵥ x + c) = iPow (dot4 x (A *ᵥ x + c) - quad4 A x) • ∑ y : Bits n, (iPow (quad4 A (x + y)) * iPow (-quad4 A y) * sgn (dot2 y c)) • vecMulVec (Pi.single (y + x) (1 : ℂ)) (Pi.single y (1 : ℂ)) := by
  intro n A hA c x
  exact QuantumOnePCA369.PauliPCA.SQaux.completed_square A hA c x
