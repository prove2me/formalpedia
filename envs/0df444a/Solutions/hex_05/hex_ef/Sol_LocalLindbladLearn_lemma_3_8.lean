-- Prove2me | solution 1 for LocalLindbladLearn.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:41:32.997187+00:00
-- url     : https://prove2.me/submissions/1989d37a-2e36-4f9f-88ed-7304610093cb

import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_67.hex_13.Def_LocalLindbladLearn_ChiMatrix
import Definitions.hex_f4.hex_8e.Def_ArbLindbladLearn_gen
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement
open LocalLindbladLearn
noncomputable section

namespace LocalPauliRecovery

variable {n : ℕ}

open LindbladTolerant.Testing.PL

def overlap (a : Pauli n) (X : Op (Qubits n)) : ℂ :=
  (∑ i, ∑ j, star (pauliMatrix a i j) * X i j) / (2 : ℂ)^n

lemma overlap_pauli (a b : Pauli n) :
    overlap a (pauliMatrix b) = if a = b then 1 else 0 := by
  unfold overlap
  have h (i j : Qubits n) : star (pauliMatrix a i j) = pauliMatrix a j i :=
    (pauliMatrix_isHermitian a).apply j i
  simp_rw [h]
  rw [Finset.sum_comm]
  change (pauliMatrix a * pauliMatrix b).trace / _ = _
  rw [trace_pauli_mul]
  split <;> simp

lemma overlap_one (a : Pauli n) :
    overlap a 1 = if a = 0 then 1 else 0 := by
  rw [← pauliMatrix_zero, overlap_pauli]

lemma chi_lr (a b : Pauli n) (A B : Op (Qubits n)) :
    chiCoeff (leftRight A B) a b = overlap a A * overlap b B := by
  unfold chiCoeff
  rw [mul_comm (overlap a A) (overlap b B)]
  unfold overlap
  rw [div_mul_div_comm, pow_two]
  congr 1
  simp only [Fintype.sum_prod_type, leftRight, star_mul', Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  ring

def project (a b : Pauli n) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun X := chiCoeff X a b
  map_add' X Y := by
    simp only [chiCoeff, Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' r X := by
    simp only [chiCoeff, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← mul_div_assoc, Finset.mul_sum]
    simp only [mul_left_comm]

lemma project_lr (a b : Pauli n) (A B : Op (Qubits n)) :
    project a b (leftRight A B) = overlap a A * overlap b B := chi_lr a b A B

lemma dissipative (c : Coeffs n) (a b : Pauli n) (ha : a ≠ 0) (hb : b ≠ 0) :
    chiCoeff (gen c) a b = c.γ a b := by
  change project a b (gen c) = _
  simp only [gen, map_add, map_sum, map_smul, map_sub, project_lr,
    overlap_pauli, overlap_one, if_neg ha, if_neg hb, smul_eq_mul,
    mul_zero, zero_mul, sub_zero, add_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single_of_mem a (by simp [ha])]
  · rw [Finset.sum_eq_single_of_mem b (by simp [hb])]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · intro i _ hi
    simp [Ne.symm hi]

lemma hamiltonian (c : Coeffs n) (a : Pauli n) (ha : a ≠ 0) :
    (c.h a : ℂ) = Complex.I / 2 * (chiCoeff (gen c) a 0 - chiCoeff (gen c) 0 a) := by
  change _ = _ * (project a 0 (gen c) - project 0 a (gen c))
  rw [← LinearMap.sub_apply]
  simp only [gen, map_add, map_sum, map_smul, map_sub, LinearMap.sub_apply, project_lr,
    overlap_pauli, overlap_one, if_neg ha, if_true, smul_eq_mul, mul_zero,
    zero_mul, one_mul, mul_one, sub_zero]
  have h : ∀ i ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0), (0 : Pauli n) ≠ i :=
    fun _ hi => (Finset.mem_filter.mp hi).2.symm
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun a : Pauli n => a ≠ 0))
    (f := fun i => ∑ j ∈ Finset.univ.filter (fun a : Pauli n => a ≠ 0), _)]
  · rw [Finset.sum_eq_single_of_mem a (by simp [ha])]
    · simp
      ring_nf
      simp [Complex.I_sq]
    · intro i _ hi
      simp [Ne.symm hi]
  · intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    simp [h i hi, h j hj]

end LocalPauliRecovery

-- The coefficient identities hold even before imposing positivity or locality.
set_option linter.unusedVariables false in
theorem solution {n : ℕ} (k : ℕ) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) :
    (∀ a ∈ Pnk n k, ((c.h a : ℝ) : ℂ) = Complex.I / 2 * (chiCoeff (gen c) a 0 - chiCoeff (gen c) 0 a)) ∧
      ∀ p ∈ Gammak n k, c.γ p.1 p.2 = chiCoeff (gen c) p.1 p.2 := by
  constructor
  · intro a ha
    apply LocalPauliRecovery.hamiltonian
    intro hz
    subst a
    simp [Pnk, weight, support] at ha
  · intro p hp
    obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp hp).2
    exact (LocalPauliRecovery.dissipative c p.1 p.2 ha hb).symm
