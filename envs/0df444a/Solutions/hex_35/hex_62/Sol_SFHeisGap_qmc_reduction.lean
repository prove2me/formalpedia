-- Prove2me | solution 1 for SFHeisGap.qmc_reduction
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:48:56.469359+00:00
-- url     : https://prove2.me/submissions/75a62b51-84b8-4f8b-9a9f-4d9b777e12bf

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian
import Definitions.hex_f5.hex_51.Def_SFHeisGap_QMC

open Matrix
open scoped ComplexOrder

open SFHeisGap

namespace QMCaux

variable {n : ℕ}

/-- `K₁ ⊗ ⋯ ⊗ Kₙ` on `n` qubits. -/
def piProd (K : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => ∏ k, K k (x k) (y k)

lemma piProd_mul (K L : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    piProd K * piProd L = piProd (fun k => K k * L k) := by
  ext x z
  simp only [piProd, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.prod_mul_distrib]

lemma piProd_one : piProd (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [piProd, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h k => congrFun h k⟩

/-- `P` on qubit `i`, identity elsewhere, as a list of factors. -/
def at1 (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k => if k = i then P else 1

lemma onQubit_eq (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i P = piProd (at1 i P) := by
  ext x y
  simp only [onQubit, piProd, at1, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl]
  have h : ∏ k ∈ Finset.univ.erase i, (if k = i then P else 1) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase i, (if x k = y k then (1 : ℂ) else 0) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [if_neg (Finset.ne_of_mem_erase hk), Matrix.one_apply]
  rw [h, Finset.prod_boole]
  by_cases hc : ∀ k, k ≠ i → x k = y k
  · rw [if_pos hc, if_pos (fun k hk => hc k (Finset.ne_of_mem_erase hk)), mul_one]
  · rw [if_neg hc, if_neg (fun h => hc (fun k hk =>
      h k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))), mul_zero]

lemma onQubit_neg (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i (-P) = -onQubit i P := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- `Y_A` as a product of single-qubit factors. -/
def W (A : Finset (Fin n)) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k => if k ∈ A then pauliY else 1

lemma yOn_eq (A : Finset (Fin n)) : yOn A = piProd (W A) := by
  ext x y
  simp only [yOn, piProd, W, Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k ∈ A
  · simp only [hk, if_true]
  · simp only [hk, if_false, Matrix.one_apply]

lemma Y_sq : pauliY * pauliY = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma W_sq (A : Finset (Fin n)) (k : Fin n) : W A k * W A k = 1 := by
  simp only [W]
  split_ifs
  · exact Y_sq
  · exact Matrix.one_mul 1

lemma yOn_sq (A : Finset (Fin n)) : yOn A * yOn A = 1 := by
  rw [yOn_eq, piProd_mul]
  simp only [W_sq]
  exact piProd_one

/-- Conjugating a product of two single-qubit operators by `Y_A`. -/
lemma conj_pair (A : Finset (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    yOn A * (onQubit i P * onQubit j Q) * yOn A =
      onQubit i (W A i * P * W A i) * onQubit j (W A j * Q * W A j) := by
  rw [yOn_eq, onQubit_eq, onQubit_eq, onQubit_eq, onQubit_eq, piProd_mul, piProd_mul,
    piProd_mul, piProd_mul]
  congr 1
  funext k
  simp only [at1]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, if_neg hij, if_pos rfl, if_neg hij, Matrix.mul_one, Matrix.mul_one]
  · by_cases hkj : k = j
    · subst hkj
      rw [if_neg hki, if_pos rfl, if_neg hki, if_pos rfl, Matrix.one_mul, Matrix.one_mul]
    · rw [if_neg hki, if_neg hkj, if_neg hki, if_neg hkj]
      simp only [Matrix.one_mul, Matrix.mul_one]
      exact W_sq A k

lemma YXY : pauliY * pauliX * pauliY = -pauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliY, pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma YZY : pauliY * pauliZ * pauliY = -pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma YYY : pauliY * pauliY * pauliY = pauliY := by
  rw [Y_sq, Matrix.one_mul]

/-- The entries of a product of two single-qubit operators. -/
lemma pair_entry (i j : Fin n) (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin n → Fin 2) :
    (onQubit i P * onQubit j Q) x y =
      if (∀ k, k ≠ i → k ≠ j → x k = y k) then P (x i) (y i) * Q (x j) (y j) else 0 := by
  rw [onQubit_eq, onQubit_eq, piProd_mul]
  simp only [piProd, at1, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj]
  rw [if_pos rfl, if_neg hij, if_neg (Ne.symm hij), if_pos rfl, Matrix.mul_one, Matrix.one_mul]
  have h : ∏ k ∈ (Finset.univ.erase i).erase j,
      ((if k = i then P else 1) * (if k = j then Q else 1)) (x k) (y k) =
      ∏ k ∈ (Finset.univ.erase i).erase j, (if x k = y k then (1 : ℂ) else 0) := by
    apply Finset.prod_congr rfl
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [if_neg hki, if_neg hkj, Matrix.one_mul, Matrix.one_apply]
  rw [h, Finset.prod_boole]
  by_cases hc : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos hc, if_pos, mul_one]
    intro k hk
    exact hc k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  · rw [if_neg hc, if_neg, mul_zero, mul_zero]
    intro h
    apply hc
    intro k hki hkj
    exact h k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)

lemma one_entry (i j : Fin n) (hij : i ≠ j) (x y : Fin n → Fin 2) :
    (1 : QOp n) x y =
      if (∀ k, k ≠ i → k ≠ j → x k = y k) then
        (if x i = y i then (1 : ℂ) else 0) * (if x j = y j then (1 : ℂ) else 0) else 0 := by
  have h1 : (1 : QOp n) = onQubit i 1 * onQubit j 1 := by
    rw [onQubit_eq, onQubit_eq, piProd_mul]
    have : (fun k => at1 i (1 : Matrix (Fin 2) (Fin 2) ℂ) k * at1 j 1 k) = fun _ => 1 := by
      funext k; simp only [at1]; split_ifs <;> simp
    rw [this, piProd_one]
  rw [h1, pair_entry i j hij]
  simp only [Matrix.one_apply]

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma singlet_entry (a b c d : Fin 2) :
    singletProj (a, b) (c, d) = (1 / 4 : ℂ) *
      ((if a = c then 1 else 0) * (if b = d then 1 else 0) - pauliZ a c * pauliZ b d -
        pauliX a c * pauliX b d - pauliY a c * pauliY b d) := by
  have h := sqrt2_inv_sq
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [singletProj, singlet, pauliX, pauliY, pauliZ, Complex.conj_ofReal] <;>
    first
    | linear_combination h
    | linear_combination (-1 : ℂ) * h
    | linear_combination (2 : ℂ) * h
    | linear_combination (-2 : ℂ) * h
    | linear_combination (1 / 2 : ℂ) * h
    | linear_combination (-1 / 2 : ℂ) * h
    | linear_combination (4 : ℂ) * h
    | linear_combination (-4 : ℂ) * h

/-- `|Ψ⁻⟩⟨Ψ⁻|_{ij} = ¼(I − Z_iZ_j − X_iX_j − Y_iY_j)`. -/
lemma singlet_pair (i j : Fin n) (hij : i ≠ j) :
    onPair i j singletProj = (1 / 4 : ℂ) • (1 - onQubit i pauliZ * onQubit j pauliZ -
      onQubit i pauliX * onQubit j pauliX - onQubit i pauliY * onQubit j pauliY) := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, one_entry i j hij,
    pair_entry i j hij, onPair, Matrix.of_apply]
  by_cases hc : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos hc]
    rw [singlet_entry]
  · simp only [if_neg hc]
    ring

/-- The conjugated singlet term on an edge between `A` and its complement. -/
lemma conj_singlet (A : Finset (Fin n)) (i j : Fin n) (hij : i ≠ j) (hA : i ∈ A ↔ j ∉ A) :
    yOn A * onPair i j singletProj * yOn A = (1 / 4 : ℂ) • (1 + onQubit i pauliZ * onQubit j pauliZ +
      onQubit i pauliX * onQubit j pauliX - onQubit i pauliY * onQubit j pauliY) := by
  rw [singlet_pair i j hij]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [yOn_sq, conj_pair A i j hij, conj_pair A i j hij, conj_pair A i j hij]
  have key : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, ∀ s : ℂ, pauliY * P * pauliY = s • P →
      onQubit i (W A i * P * W A i) * onQubit j (W A j * P * W A j) =
        s • (onQubit i P * onQubit j P) := by
    intro P s hP
    have hsm : ∀ (k : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ), onQubit k (s • M) = s • onQubit k M := by
      intro k M
      ext x y
      simp only [onQubit, Matrix.of_apply, Matrix.smul_apply]
      split_ifs <;> simp
    by_cases hi : i ∈ A
    · have hj : j ∉ A := hA.mp hi
      simp only [W, if_pos hi, if_neg hj, Matrix.one_mul, Matrix.mul_one, hP, hsm,
        Matrix.smul_mul]
    · have hj : j ∈ A := by
        by_contra hj; exact hi (hA.mpr hj)
      simp only [W, if_neg hi, if_pos hj, Matrix.one_mul, Matrix.mul_one, hP, hsm,
        Matrix.mul_smul]
  rw [key pauliZ (-1) (by rw [YZY]; simp), key pauliX (-1) (by rw [YXY]; simp),
    key pauliY 1 (by rw [YYY]; simp)]
  module

end QMCaux

open scoped Matrix.Norms.L2Operator

open QMCaux in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hbip : ∀ i j, G.Adj i j → (i ∈ A ↔ j ∉ A)) (J : Fin n → Fin n → ℝ)
    (hJ : ∀ i j, i < j → G.Adj i j → 0 < J i j) :
    (∃ c : ℝ, IsSFHam (yOn A * hQMC G J * yOn A + (c : ℂ) • (1 : QOp n))) ∧
      eigAsc (yOn A * hQMC G J * yOn A) = eigAsc (hQMC G J) := by
  classical
  set E := (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2) with hE
  have hconj : yOn A * hQMC G J * yOn A = -∑ p ∈ E, (J p.1 p.2 : ℂ) • ((1 / 4 : ℂ) •
      (1 + onQubit p.1 pauliZ * onQubit p.2 pauliZ + onQubit p.1 pauliX * onQubit p.2 pauliX -
        onQubit p.1 pauliY * onQubit p.2 pauliY)) := by
    unfold hQMC
    rw [Matrix.mul_neg, Matrix.neg_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Matrix.mul_smul, Matrix.smul_mul,
      conj_singlet A p.1 p.2 (ne_of_lt hp.1) (hbip p.1 p.2 hp.2)]
  refine ⟨⟨∑ p ∈ E, J p.1 p.2 / 4, ?_⟩, ?_⟩
  · -- the Suzuki-Fisher data
    let D : HeisData n :=
      { G := G
        Jz := fun i j => J i j / 4
        Jxx := fun i j => J i j / 4
        Jyy := fun i j => -(J i j / 4)
        Jxy := fun _ _ => 0
        Jyx := fun _ _ => 0
        μx := fun _ => 0
        μy := fun _ => 0
        μz := fun _ => 0 }
    refine ⟨D, ⟨?_, fun i => le_refl 0⟩, ?_⟩
    · intro p hp
      have hp' : p.1 < p.2 ∧ G.Adj p.1 p.2 := by
        simpa [HeisData.edges, D] using hp
      have hJp : 0 < J p.1 p.2 := hJ p.1 p.2 hp'.1 hp'.2
      have hdiag : D.couplingMat p.1 p.2 =
          Matrix.diagonal ![J p.1 p.2 / 4, -(J p.1 p.2 / 4)] := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [HeisData.couplingMat, D]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      fin_cases i
      · simp [D, abs_of_pos hJp]
      · simp [D, abs_of_pos hJp]
    · rw [hconj]
      have hedges : D.edges = E := by
        simp only [HeisData.edges, hE, D]
      simp only [HeisData.ham, hedges, HeisData.bondTerm, D]
      simp only [Complex.ofReal_zero, zero_smul, add_zero, Finset.sum_const_zero, sub_zero]
      have hc : ((∑ p ∈ E, J p.1 p.2 / 4 : ℝ) : ℂ) • (1 : QOp n) =
          ∑ p ∈ E, ((J p.1 p.2 / 4 : ℝ) : ℂ) • (1 : QOp n) := by
        rw [Complex.ofReal_sum, Finset.sum_smul]
      rw [hc, neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p _
      push_cast
      module
  · -- similar matrices have the same eigenvalues
    unfold eigAsc
    congr 3
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, yOn_sq, Matrix.mul_one]
