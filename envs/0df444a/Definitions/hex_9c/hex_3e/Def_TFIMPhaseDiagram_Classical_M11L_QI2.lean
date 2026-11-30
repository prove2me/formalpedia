-- Prove2me | Definitions.hex_9c.hex_3e.Def_TFIMPhaseDiagram_Classical_M11L_QI2
-- name    : TFIMPhaseDiagram_Classical_M11L_QI2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:24:31.630402+00:00
-- url     : https://prove2.me/theorems/9c3e3cb4-6aed-47a3-b2ae-0c474ae58c29
-- title:
--   Theorem 11 program verification, module QI2
-- statement:
--   Library module `QI2` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_fc.hex_0a.Def_TFIMPhaseDiagram_Classical_traceSetup
import Definitions.hex_2c.hex_d1.Def_TFIMPhaseDiagram_Classical_trotterTarget
set_option linter.all false

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical.QIb
open TFIMPhaseDiagram.Classical Matrix

variable {n : ℕ}

def sg (η : Fin n → ℝ) (i : Fin n) (b : Bool) : ℂ := if η i < 0 ∧ b = true then -1 else 1
def uvec (η : Fin n → ℝ) (a : Bits n) : ℂ := ∏ i, sg η i (a i)
def U (η : Fin n → ℝ) : QMat n := diagonal (uvec η)

lemma sg_sq (η : Fin n → ℝ) (i : Fin n) (b : Bool) : sg η i b * sg η i b = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma uvec_sq (η : Fin n → ℝ) (a : Bits n) : uvec η a * uvec η a = 1 := by
  unfold uvec; rw [← Finset.prod_mul_distrib]; simp [sg_sq]

lemma U_sq (η : Fin n → ℝ) : U η * U η = 1 := by
  unfold U; rw [diagonal_mul_diagonal]
  ext a b; simp only [diagonal_apply, Matrix.one_apply, uvec_sq]

lemma U_conj_apply (η : Fin n → ℝ) (A : QMat n) (a b : Bits n) :
    (U η * A * U η) a b = uvec η a * A a b * uvec η b := by
  unfold U; rw [mul_diagonal, diagonal_mul]

lemma U_mul_conj (η : Fin n → ℝ) (A B : QMat n) :
    U η * (A * B) * U η = (U η * A * U η) * (U η * B * U η) := by
  have h := U_sq η
  calc U η * (A * B) * U η = U η * A * (U η * U η) * B * U η := by rw [h]; simp [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

def psign (η : Fin n → ℝ) (P : Fin n → Pauli) : ℂ :=
  ∏ i, (if η i < 0 ∧ (P i = .X ∨ P i = .Y) then -1 else 1)

lemma site_conj (η : Fin n → ℝ) (i : Fin n) (p : Pauli) (x y : Bool) :
    sg η i x * pauliEntry p x y * sg η i y =
      (if η i < 0 ∧ (p = .X ∨ p = .Y) then -1 else 1) * pauliEntry p x y := by
  by_cases hη : η i < 0 <;> cases p <;> cases x <;> cases y <;>
    simp [sg, pauliEntry, hη, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.one_apply, Matrix.diagonal_apply]

lemma U_pauli (η : Fin n → ℝ) (P : Fin n → Pauli) :
    U η * pauliString P * U η = psign η P • pauliString P := by
  ext a b
  rw [U_conj_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [uvec, pauliString, psign]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => site_conj η i (P i) (a i) (b i))

lemma psign_local_X (η : Fin n → ℝ) (i : Fin n) :
    psign η (fun j => if j = i then Pauli.X else Pauli.I) = if η i < 0 then -1 else 1 := by
  unfold psign
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma psign_local_Z (η : Fin n → ℝ) (i : Fin n) :
    psign η (fun j => if j = i then Pauli.Z else Pauli.I) = 1 := by
  unfold psign
  apply Finset.prod_eq_one; intro j _
  by_cases hj : j = i <;> simp [hj]

lemma U_X (η : Fin n → ℝ) (i : Fin n) :
    U η * localPauli .X i * U η = (if η i < 0 then (-1 : ℂ) else 1) • localPauli .X i := by
  unfold localPauli; rw [U_pauli, psign_local_X]

lemma U_Z (η : Fin n → ℝ) (i : Fin n) : U η * localPauli .Z i * U η = localPauli .Z i := by
  unfold localPauli; rw [U_pauli, psign_local_Z, one_smul]

lemma U_sum (η : Fin n → ℝ) (f : Fin n → QMat n) :
    U η * (∑ i, f i) * U η = ∑ i, U η * f i * U η := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

lemma U_smul (η : Fin n → ℝ) (c : ℂ) (A : QMat n) : U η * (c • A) * U η = c • (U η * A * U η) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma U_add (η : Fin n → ℝ) (A B : QMat n) : U η * (A + B) * U η = U η * A * U η + U η * B * U η := by
  rw [Matrix.mul_add, Matrix.add_mul]

lemma U_hx (η : Fin n → ℝ) : U η * hx η * U η = hx (fun i => |η i|) := by
  unfold hx
  rw [U_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [U_smul, U_X, smul_smul]
  congr 1
  show (η i : ℂ) * (if η i < 0 then (-1 : ℂ) else 1) = ((|η i| : ℝ) : ℂ)
  by_cases h : η i < 0
  · rw [if_pos h, abs_of_neg h]; push_cast; ring
  · rw [if_neg h, abs_of_nonneg (not_lt.mp h)]; ring

lemma U_hz (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    U η * hz J h * U η = hz J h := by
  unfold hz
  rw [U_add, U_smul, U_sum, U_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [U_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [U_smul, U_mul_conj, U_Z, U_Z]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [U_smul, U_Z]

lemma U_ham (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    U η * hamiltonian J h η * U η = hamiltonian J h (fun i => |η i|) := by
  unfold hamiltonian; rw [U_add, U_hz, U_hx]

lemma U_inv (η : Fin n → ℝ) : (U η)⁻¹ = U η := inv_eq_left_inv (U_sq η)

lemma U_isUnit (η : Fin n → ℝ) : IsUnit (U η) := ⟨⟨U η, U η, U_sq η, U_sq η⟩, rfl⟩

lemma U_exp (η : Fin n → ℝ) (A : QMat n) : U η * matrixExp A * U η = matrixExp (U η * A * U η) := by
  unfold matrixExp
  have := Matrix.exp_conj (U η) A (U_isUnit η)
  rw [U_inv] at this
  exact this.symm

lemma U_pow (η : Fin n → ℝ) (A : QMat n) : ∀ k : ℕ, U η * (A ^ k) * U η = (U η * A * U η) ^ k
  | 0 => by simp [U_sq]
  | k + 1 => by rw [pow_succ, U_mul_conj, U_pow η A k, pow_succ]

lemma U_trotter (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (M : ℕ) :
    U η * trotter J h η M * U η = trotter J h (fun i => |η i|) M := by
  unfold trotter
  rw [U_pow, U_mul_conj, U_exp, U_exp, U_smul, U_smul, U_hz, U_hx]

lemma trace_conj (η : Fin n → ℝ) (O A : QMat n) :
    Matrix.trace (O * A) = Matrix.trace ((U η * O * U η) * (U η * A * U η)) := by
  rw [← U_mul_conj, Matrix.mul_assoc, Matrix.trace_mul_comm (U η) _, Matrix.mul_assoc, U_sq, Matrix.mul_one]

lemma pauliI_one : pauliString (fun _ : Fin n => Pauli.I) = 1 := by
  ext a b
  simp only [pauliString, pauliEntry, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma xSubset_empty : xSubset (∅ : Finset (Fin n)) = 1 := by
  unfold xSubset; simp only [Finset.notMem_empty, if_false]; exact pauliI_one

lemma U_one (η : Fin n → ℝ) : U η * (1 : QMat n) * U η = 1 := by rw [Matrix.mul_one, U_sq]

lemma tr_conj_exp (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (P : Fin n → Pauli) :
    Matrix.trace (pauliString P * matrixExp (hamiltonian J h η)) =
      psign η P * Matrix.trace (pauliString P * matrixExp (hamiltonian J h (fun i => |η i|))) := by
  rw [trace_conj η, U_pauli, U_exp, U_ham, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma tr_conj_trot (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (M : ℕ) (P : Fin n → Pauli) :
    Matrix.trace (pauliString P * trotter J h η M) =
      psign η P * Matrix.trace (pauliString P * trotter J h (fun i => |η i|) M) := by
  rw [trace_conj η, U_pauli, U_trotter, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma tr_conj_exp1 (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    Matrix.trace (matrixExp (hamiltonian J h η)) =
      Matrix.trace (matrixExp (hamiltonian J h (fun i => |η i|))) := by
  have := trace_conj η 1 (matrixExp (hamiltonian J h η))
  rw [U_one, U_exp, U_ham, Matrix.one_mul, Matrix.one_mul] at this
  exact this

lemma tr_conj_trot1 (η : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (M : ℕ) :
    Matrix.trace (trotter J h η M) = Matrix.trace (trotter J h (fun i => |η i|) M) := by
  have := trace_conj η 1 (trotter J h η M)
  rw [U_one, U_trotter, Matrix.one_mul, Matrix.one_mul] at this
  exact this

lemma psign_sq (η : Fin n → ℝ) (P : Fin n → Pauli) : ‖psign η P‖ = 1 := by
  unfold psign
  rw [norm_prod]
  apply Finset.prod_eq_one; intro i _; split_ifs <;> simp

lemma yCount_xS (S : Finset (Fin n)) : yCount (fun i => if i ∈ S then Pauli.X else Pauli.I) = 0 := by
  unfold yCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; show ¬ (if i ∈ S then Pauli.X else Pauli.I) = Pauli.Y; split_ifs <;> simp


end TFIMPhaseDiagram.Classical.QIb


