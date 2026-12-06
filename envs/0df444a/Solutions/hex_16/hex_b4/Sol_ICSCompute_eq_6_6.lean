-- Prove2me | solution 1 for ICSCompute.eq_6_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:59:57.1625+00:00
-- url     : https://prove2.me/submissions/ba0d8520-09f4-47d4-b5b3-e7d5c20a852f

import Mathlib
import Definitions.hex_2f.hex_b6.Def_ICSCompute_Tmat

namespace ICSCompute

namespace E66Proof


open QAlgorithms

variable {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

theorem prod_sum_pi {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (f : (i : Fin n) → κ i → ℂ) :
    ∏ i, ∑ c, f i c = ∑ y : (i : Fin n) → κ i, ∏ i, f i (y i) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem qBlock_TV (V : (i : Fin n) → Matrix (Bool × E i) (Bool × E i) ℂ)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (h : Qubits n → Qubits n) (x y : Qubits n) :
    qBlock (TV V U h) x y = Bprod V U h x y := by
  ext ε ε'
  simp only [qBlock, TV, connectU, ptraceR, onRE, onRQ, UCmat, Bprod, piTensor, Bsub, Bblk, Ux,
    Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [prod_sum_pi]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.prod_mul_distrib]


theorem eq_6_6 {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (V : (i : Fin n) → Matrix (Bool × E i) (Bool × E i) ℂ)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (h : Qubits n → Qubits n)
    (y : Qubits n) (η : ((i : Fin n) → E i) → ℂ) :
    Matrix.mulVec (TV V U h) (fun p => (if p.1 = y then 1 else 0) * η p.2) =
      ∑ r : Qubits n, fun p : Qubits n × ((i : Fin n) → E i) =>
        (if p.1 = r then 1 else 0) * (Matrix.mulVec (Bprod V U h r y) η) p.2 := by
  funext ⟨q, ε⟩
  have hT : ∀ ε', TV V U h (q, ε) (y, ε') = Bprod V U h q y ε ε' := by
    intro ε'
    have := congrFun (congrFun (qBlock_TV V U h q y) ε) ε'
    simpa [qBlock] using this
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [hT]

end E66Proof

end ICSCompute

open ICSCompute QAlgorithms in
theorem solution {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (V : (i : Fin n) → Matrix (Bool × E i) (Bool × E i) ℂ)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (h : Qubits n → Qubits n)
    (y : Qubits n) (η : ((i : Fin n) → E i) → ℂ) :
    Matrix.mulVec (TV V U h) (fun p => (if p.1 = y then 1 else 0) * η p.2) =
      ∑ r : Qubits n, fun p : Qubits n × ((i : Fin n) → E i) =>
        (if p.1 = r then 1 else 0) * (Matrix.mulVec (Bprod V U h r y) η) p.2 :=
  E66Proof.eq_6_6 V U h y η

#print axioms solution
