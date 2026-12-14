-- Prove2me | solution 1 for ArbLindbladLearn.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:42:10.38+00:00
-- url     : https://prove2.me/submissions/531ad8b8-c393-4d90-b4ea-0256d8682b5d

import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_5d.hex_59.Def_ArbLindbladLearn_signal
import Definitions.hex_c9.hex_c0.Def_ArbLindbladLearn_chiCoeff
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_03.hex_d7.Def_ArbLindbladLearn_pairWitness

set_option autoImplicit false
open scoped ComplexOrder Matrix
open LindbladTolerant.Testing ArbLindbladLearn
noncomputable section

namespace BellResponse
open LindbladTolerant.Testing.PL
variable {n : ℕ}

def amp (A B : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun g := bellForm (choiJ g) (bellVec A) (bellVec B)
  map_add' g h := by
    simp only [bellForm, choiJ, Matrix.add_apply, add_div, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z g := by
    simp only [bellForm, choiJ, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def coord (a b : Pauli n) := amp (pauliMatrix a) (pauliMatrix b)

lemma coord_eq (a b : Pauli n) (g : Super (Qubits n) (Qubits n)) :
    coord a b g = chiCoeff g a b := by
  change bellForm _ _ _ = _
  unfold bellForm chiCoeff
  simp only [Fintype.sum_prod_type, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  have h : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ^ 2 = (2 : ℂ)^n := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^n)
  simp only [bellVec, choiJ, leftRight, star_div₀, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  rw [show starRingEnd ℂ (pauliMatrix b s j) = pauliMatrix b j s from
    (pauliMatrix_isHermitian b).apply j s]
  have h' : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 := by positivity
  field_simp
  rw [h]
  ring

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
  unfold chiCoeff overlap
  rw [div_mul_div_comm, pow_two]
  congr 1
  conv_rhs => rw [mul_comm]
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

open scoped Matrix.Norms.Operator in
lemma signal_deriv (c : Coeffs n) (A B : Op (Qubits n)) :
    HasDerivAt (signal c A B) (amp A B (gen c)) 0 := by
  have he : HasDerivAt (evolution (gen c)) (gen c) 0 := by
    change HasDerivAt (fun t : ℝ => NormedSpace.exp ((t:ℂ) • gen c)) (gen c) (0 : ℝ)
    simpa [Complex.coe_smul, NormedSpace.exp_zero] using!
      (hasDerivAt_exp_smul_const (gen c) (0 : ℝ))
  exact ((amp A B).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 he

lemma witness_deriv (c : Coeffs n) (A : Op (Qubits n)) :
    deriv (witnessSignal c A) 0 = (amp A A (gen c)).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (signal_deriv c A A)).deriv

lemma pair_amp (g : Super (Qubits n) (Qubits n)) (A B : Op (Qubits n)) (z : ℂ)
    (hz : star z * z = 1) :
    let V := ((Real.sqrt 2 : ℂ)⁻¹) • (A + z • B)
    amp V V g = (amp A A g + amp B B g + z * amp A B g + star z * amp B A g) / 2 := by
  let V := ((Real.sqrt 2 : ℂ)⁻¹) • (A + z • B)
  have vec (i : Qubits n × Qubits n) : bellVec V i =
      ((Real.sqrt 2 : ℂ)⁻¹) * (bellVec A i + z * bellVec B i) := by
    simp only [V, bellVec, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hr : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  have hri : star ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    simp [← sq, hr]
  change bellForm (choiJ g) (bellVec V) (bellVec V) = _
  simp only [amp, LinearMap.coe_mk, AddHom.coe_mk, bellForm,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [vec i, vec j, star_mul', star_add, star_mul']
  generalize ((Real.sqrt 2 : ℂ)⁻¹) = r at *
  linear_combination
    ((star (bellVec A i) + star z * star (bellVec B i)) * (choiJ g i j) *
      (bellVec A j + z * bellVec B j)) * hri +
    (star (bellVec B i) * choiJ g i j * bellVec B j / 2) * hz

lemma pauli_deriv (c : Coeffs n) (a : Pauli n) :
    deriv (witnessSignal c (pauliMatrix a)) 0 = (chiCoeff (gen c) a a).re := by
  rw [witness_deriv, ← coord_eq]
  rfl

lemma pair_deriv (c : Coeffs n) (a b : Pauli n) :
    deriv (witnessSignal c (pairWitness a b)) 0 =
      ((chiCoeff (gen c) a a).re + (chiCoeff (gen c) b b).re +
      (chiCoeff (gen c) a b).re + (chiCoeff (gen c) b a).re) / 2 := by
  have h := pair_amp (gen c) (pauliMatrix a) (pauliMatrix b) 1 (by simp)
  simp only [one_smul, star_one, one_mul] at h
  rw [witness_deriv, pairWitness, h]
  simp only [← coord_eq, coord, Complex.div_ofNat_re, Complex.add_re]

lemma pairI_deriv (c : Coeffs n) (a b : Pauli n) :
    deriv (witnessSignal c (pairWitnessI a b)) 0 =
      ((chiCoeff (gen c) a a).re + (chiCoeff (gen c) b b).re -
      (chiCoeff (gen c) a b).im + (chiCoeff (gen c) b a).im) / 2 := by
  have h := pair_amp (gen c) (pauliMatrix a) (pauliMatrix b) Complex.I (by simp)
  rw [witness_deriv, pairWitnessI, h]
  simp [← coord_eq, coord, sub_eq_add_neg]

lemma gamma_conj (c : Coeffs n) (hc : IsLindbladCoeffs c) (a b : Pauli n)
    (ha : a ≠ 0) (hb : b ≠ 0) : c.γ b a = star (c.γ a b) :=
  (hc.isHermitian.apply ⟨b, hb⟩ ⟨a, ha⟩).symm

end BellResponse
open BellResponse

theorem solution {n : ℕ} (c : Coeffs n) (hc : IsLindbladCoeffs c) :
    (∀ a : Pauli n, a ≠ 0 →
      c.h a = deriv (witnessSignal c (pairWitnessI a 0)) 0 -
        (deriv (witnessSignal c (pauliMatrix a)) 0 +
          deriv (witnessSignal c (pauliMatrix 0)) 0) / 2) ∧
    (∀ a : Pauli n, a ≠ 0 → c.γ a a = ((deriv (witnessSignal c (pauliMatrix a)) 0 : ℝ) : ℂ)) ∧
    (∀ a b : Pauli n, a ≠ 0 → b ≠ 0 → a ≠ b →
      c.γ a b =
        ⟨deriv (witnessSignal c (pairWitness a b)) 0 -
            (deriv (witnessSignal c (pauliMatrix a)) 0 +
              deriv (witnessSignal c (pauliMatrix b)) 0) / 2,
          (deriv (witnessSignal c (pauliMatrix a)) 0 +
              deriv (witnessSignal c (pauliMatrix b)) 0) / 2 -
            deriv (witnessSignal c (pairWitnessI a b)) 0⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have e := congrArg Complex.re (hamiltonian c a ha)
    simp at e
    rw [pairI_deriv, pauli_deriv, pauli_deriv]
    linarith
  · intro a ha
    rw [pauli_deriv, dissipative c a a ha ha]
    have e := congrArg Complex.im (gamma_conj c hc a a ha ha)
    simp at e
    exact Complex.ext rfl (by simp; linarith)
  · intro a b ha hb _
    rw [pair_deriv, pairI_deriv, pauli_deriv, pauli_deriv,
      dissipative c a b ha hb, dissipative c b a hb ha, gamma_conj c hc a b ha hb]
    apply Complex.ext <;> simp <;> ring
