-- Prove2me | solution 1 for RobustLindbladLearn.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:46:43.495425+00:00
-- url     : https://prove2.me/submissions/f6bfdf1c-7242-49d8-8479-51320a3dfbf2

import Mathlib
import Definitions.hex_10.hex_4b.Def_RobustLindbladLearn_Geometry
import Theorems.hex_a9.hex_6e.Thm_RobustLindbladLearn_lemma_2_1
import Theorems.hex_5c.hex_93.Thm_RobustLindbladLearn_lemma_4_1

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped BigOperators Matrix ComplexOrder Classical

open RobustLindbladLearn
open LindbladTolerant.Testing

namespace RL81

section PauliOrth

variable {n : ℕ}

/-- The Frobenius pairing `Tr(X† Y)`. -/
def ip (X Y : MOp n) : ℂ := ∑ i, ∑ j, star (X i j) * Y i j

lemma onePauli_orth (p q : Fin 4) :
    ∑ a : Bool, ∑ b : Bool, star (onePauli p a b) * onePauli q a b = if p = q then 2 else 0 := by
  fin_cases p <;> fin_cases q <;> simp [onePauli, Fintype.sum_bool] <;> norm_num

lemma pm_orth (P Q : Pauli n) : ip (pm P) (pm Q) = if P = Q then (2 : ℂ) ^ n else 0 := by
  unfold ip
  simp only [pm, pauliMatrix, star_prod, ← Finset.prod_mul_distrib]
  have h1 : ∀ x : Qubits n, ∑ y : Qubits n, ∏ i, star (onePauli (P i) (x i) (y i)) * onePauli (Q i) (x i) (y i) =
      ∏ i, ∑ b : Bool, star (onePauli (P i) (x i) b) * onePauli (Q i) (x i) b := by
    intro x
    rw [Fintype.prod_sum (fun i (b : Bool) => star (onePauli (P i) (x i) b) * onePauli (Q i) (x i) b)]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (a : Bool) => ∑ b : Bool, star (onePauli (P i) a b) * onePauli (Q i) a b)]
  simp_rw [onePauli_orth]
  by_cases hPQ : P = Q
  · subst hPQ; simp
  · rw [if_neg hPQ]
    obtain ⟨i, hi⟩ : ∃ i, P i ≠ Q i := by
      by_contra h; push_neg at h; exact hPQ (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma pm_zero : pm (0 : Pauli n) = 1 := by
  ext x y
  simp only [pm, pauliMatrix, Pi.zero_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; rw [if_pos rfl]; apply Finset.prod_eq_one; intro i _; simp [onePauli]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h'; push_neg at h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [onePauli, hi])

lemma ip_one (S : Pauli n) : ip (pm S) 1 = if S = 0 then (2 : ℂ) ^ n else 0 := by
  rw [← pm_zero, pm_orth]

lemma ip_add (X Y Z : MOp n) : ip X (Y + Z) = ip X Y + ip X Z := by
  unfold ip; simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma ip_smul (X Y : MOp n) (c : ℂ) : ip X (c • Y) = c * ip X Y := by
  unfold ip; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma ip_zero (X : MOp n) : ip X 0 = 0 := by unfold ip; simp

lemma ip_sum {ι : Type*} (s : Finset ι) (X : MOp n) (f : ι → MOp n) :
    ip X (∑ i ∈ s, f i) = ∑ i ∈ s, ip X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add, ih]

lemma card_qubits : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := by
  simp [Fintype.card_fun, Fintype.card_bool]

lemma chi_lr (A B : MOp n) (P Q : Pauli n) :
    chi (lr A B) P Q = ip (pm P) A * ip (pm Q) B / ((2 : ℂ) ^ n) ^ 2 := by
  unfold chi frobeniusInner
  rw [card_qubits]
  congr 1
  simp only [lr, leftRight, Fintype.sum_prod_type, star_mul']
  have hfac : ∀ i : Qubits n, ∑ j, ∑ r, ∑ s, star (pm P i r) * star (pm Q s j) * (A i r * B s j) =
      ∑ r, star (pm P i r) * A i r * ip (pm Q) B := by
    intro i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    unfold ip
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [hfac]
  unfold ip
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]

lemma chi_add (L L' : SOp n) (P Q : Pauli n) : chi (L + L') P Q = chi L P Q + chi L' P Q := by
  unfold chi frobeniusInner
  rw [← add_div]
  congr 1
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma chi_smul (c : ℂ) (L : SOp n) (P Q : Pauli n) : chi (c • L) P Q = c * chi L P Q := by
  unfold chi frobeniusInner
  rw [mul_div_assoc']
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma chi_sub (L L' : SOp n) (P Q : Pauli n) : chi (L - L') P Q = chi L P Q - chi L' P Q := by
  rw [sub_eq_add_neg, chi_add, ← neg_one_smul ℂ L', chi_smul]; ring

lemma chi_zero (P Q : Pauli n) : chi (0 : SOp n) P Q = 0 := by
  unfold chi frobeniusInner; simp

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → SOp n) (P Q : Pauli n) :
    chi (∑ i ∈ s, f i) P Q = ∑ i ∈ s, chi (f i) P Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, chi_add, ih]

end PauliOrth

section Coeffs

variable {n : ℕ}

lemma ip_ham (R : Pauli n) (h : Pauli n → ℂ) :
    ip (pm R) (∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0), h P • pm P) =
      if R ≠ 0 then (2 : ℂ) ^ n * h R else 0 := by
  rw [ip_sum]
  simp_rw [ip_smul, pm_orth]
  by_cases hR : R ≠ 0
  · rw [if_pos hR, Finset.sum_eq_single R]
    · simp [mul_comm]
    · intro P _ hP; rw [if_neg (Ne.symm hP), mul_zero]
    · intro h'; exact absurd (by simp [hR]) h'
  · rw [if_neg hR]
    push_neg at hR
    apply Finset.sum_eq_zero
    intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    rw [if_neg (fun h' => hP (by rw [← h']; exact hR)), mul_zero]

lemma chi_ham (H : MOp n) (R S : Pauli n) :
    chi (hamSuper H) R S = -Complex.I * (ip (pm R) H * ip (pm S) 1 - ip (pm R) 1 * ip (pm S) H) /
      ((2 : ℂ) ^ n) ^ 2 := by
  unfold hamSuper
  rw [chi_smul, chi_sub, chi_lr, chi_lr]
  ring

lemma chi_diss (P' Q' R S : Pauli n) :
    chi (dissBasis P' Q') R S = (ip (pm R) (pm P') * ip (pm S) (pm Q') - (1 / 2) *
      (ip (pm R) (pm Q' * pm P') * ip (pm S) 1 + ip (pm R) 1 * ip (pm S) (pm Q' * pm P'))) /
        ((2 : ℂ) ^ n) ^ 2 := by
  unfold dissBasis
  rw [chi_sub, chi_smul, chi_add, chi_lr, chi_lr, chi_lr]
  ring

lemma coeffs_genHG_G (x : CoeffArray n) (R S : Pauli n) (hR : R ≠ 0) (hS : S ≠ 0) :
    (coeffs (genHG x)).2 R S = x.2 R S := by
  unfold coeffs extract genHG
  simp only
  rw [chi_add, chi_ham, chi_sum]
  simp_rw [chi_sum, chi_smul, chi_diss, ip_one, pm_orth]
  rw [if_neg hS, if_neg hR]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_div, mul_zero, sub_self]
  rw [Finset.sum_eq_single R]
  · rw [Finset.sum_eq_single S]
    · simp only [if_true]
      field_simp
      try simp
    · intro Q _ hQ
      rw [if_neg (Ne.symm hQ)]; simp
    · intro h'; exact absurd (by simp [hS]) h'
  · intro P _ hP
    apply Finset.sum_eq_zero
    intro Q _
    rw [if_neg (Ne.symm hP)]; simp
  · intro h'; exact absurd (by simp [hR]) h'

lemma diss_sym (P' Q' R : Pauli n) (hP' : P' ≠ 0) (hQ' : Q' ≠ 0) :
    chi (dissBasis P' Q') R 0 = chi (dissBasis P' Q') 0 R := by
  rw [chi_diss, chi_diss, pm_orth 0 P', pm_orth 0 Q', if_neg (Ne.symm hP'), if_neg (Ne.symm hQ'),
    ip_one 0, if_pos rfl]
  ring

lemma coeffs_genHG_h (x : CoeffArray n) (R : Pauli n) (hR : R ≠ 0) :
    (coeffs (genHG x)).1 R = x.1 R := by
  show Complex.I / 2 * (chi (genHG x) R 0 - chi (genHG x) 0 R) = x.1 R
  unfold genHG
  rw [chi_add, chi_add]
  have hD : chi (∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
      ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), x.2 P Q • dissBasis P Q) R 0 =
      chi (∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
      ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), x.2 P Q • dissBasis P Q) 0 R := by
    simp_rw [chi_sum, chi_smul]
    apply Finset.sum_congr rfl; intro P hP
    apply Finset.sum_congr rfl; intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
    rw [diss_sym P Q R hP hQ]
  rw [hD, chi_ham, chi_ham, ip_ham, ip_ham, ip_one, ip_one, if_pos hR, if_neg hR, if_pos rfl]
  have hz : ¬ ((0 : Pauli n) ≠ 0) := by simp
  rw [if_neg hz]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end Coeffs

section Restrict

variable {n : ℕ}

lemma genHG_congr (x y : CoeffArray n) (h1 : ∀ P : Pauli n, P ≠ 0 → x.1 P = y.1 P)
    (h2 : ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q = y.2 P Q) : genHG x = genHG y := by
  unfold genHG
  congr 1
  · congr 1
    apply Finset.sum_congr rfl; intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    rw [h1 P hP]
  · apply Finset.sum_congr rfl; intro P hP
    apply Finset.sum_congr rfl; intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
    rw [h2 P Q hP hQ]

/-- The coefficient restriction to `B`. -/
def restrC (B : Finset (Fin n)) (x : CoeffArray n) : CoeffArray n :=
  ((fun P => if support P ⊆ B then x.1 P else 0),
    (fun P Q => if support P ⊆ B ∧ support Q ⊆ B then x.2 P Q else 0))

lemma canRestrict_eq (B : Finset (Fin n)) (L : SOp n) :
    canRestrict B L = genHG (restrC B (coeffs L)) := rfl

lemma hc_restrict (k : ℕ) (B : Finset (Fin n)) (D : Decomp n) (P : Pauli n) :
    hamCoeffs k (fun e => restrictTD B (D e)) P = if support P ⊆ B then hamCoeffs k D P else 0 := by
  unfold hamCoeffs restrictTD
  by_cases h : support P ⊆ B
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

lemma ks_restrict (k : ℕ) (B : Finset (Fin n)) (D : Decomp n) (P Q : Pauli n) :
    kossak k (fun e => restrictTD B (D e)) P Q =
      if support P ⊆ B ∧ support Q ⊆ B then kossak k D P Q else 0 := by
  unfold kossak restrictTD
  by_cases hP : support P ⊆ B <;> by_cases hQ : support Q ⊆ B <;> simp [hP, hQ]

lemma genK_eq (k : ℕ) (D : Decomp n) : genK k D = genHG (hamCoeffs k D, kossak k D) := by
  obtain ⟨C, _, hC⟩ := RobustLindbladLearn.lemma_2_1 k
  exact (hC n D).1

lemma genHG_inj (k : ℕ) (x y : CoeffArray n) (h : genHG x = genHG y) :
    (∀ P : Pauli n, P ≠ 0 → x.1 P = y.1 P) ∧ ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q = y.2 P Q := by
  obtain ⟨C, _, hC⟩ := RobustLindbladLearn.lemma_2_1 k
  exact (hC n (fun _ => ⟨fun _ => 0, 0, fun a _ => Fin.elim0 a⟩)).2.1 x y h

lemma restrict_genK (k : ℕ) (B : Finset (Fin n)) (D : Decomp n) :
    genK k (fun e => restrictTD B (D e)) = canRestrict B (genK k D) := by
  rw [genK_eq, canRestrict_eq, genK_eq k D]
  apply genHG_congr
  · intro P hP
    simp only [restrC]
    rw [hc_restrict, coeffs_genHG_h _ P hP]
  · intro P Q hP hQ
    simp only [restrC]
    rw [ks_restrict, coeffs_genHG_G _ P Q hP hQ]

lemma restrict_idem (B B' : Finset (Fin n)) (hBB : B ⊆ B') (L : SOp n) :
    canRestrict B (canRestrict B' L) = canRestrict B L := by
  rw [canRestrict_eq B (canRestrict B' L), canRestrict_eq B' L, canRestrict_eq B L]
  apply genHG_congr
  · intro P hP
    simp only [restrC]
    rw [coeffs_genHG_h _ P hP]
    simp only [restrC]
    by_cases h : support P ⊆ B
    · rw [if_pos h, if_pos h, if_pos (h.trans hBB)]
    · rw [if_neg h, if_neg h]
  · intro P Q hP hQ
    simp only [restrC]
    rw [coeffs_genHG_G _ P Q hP hQ]
    simp only [restrC]
    by_cases h : support P ⊆ B ∧ support Q ⊆ B
    · rw [if_pos h, if_pos h, if_pos ⟨h.1.trans hBB, h.2.trans hBB⟩]
    · rw [if_neg h, if_neg h]

end Restrict

section Merge

variable {n : ℕ}

/-- The empty term. -/
def zTD : TermData n := ⟨fun _ => 0, 0, fun a _ => Fin.elim0 a⟩

/-- Merge two terms: add Hamiltonians, concatenate jumps. -/
def mergeTD (τ₁ τ₂ : TermData n) : TermData n :=
  ⟨fun P => τ₁.ham P + τ₂.ham P, τ₁.r + τ₂.r,
    fun a P => Fin.addCases (fun a₁ => τ₁.jump a₁ P) (fun a₂ => τ₂.jump a₂ P) a⟩

lemma lr_add_left (A A' B : MOp n) : lr (A + A') B = lr A B + lr A' B := by
  ext ij rs; simp [lr, leftRight, add_mul]

lemma lr_add_right (A B B' : MOp n) : lr A (B + B') = lr A B + lr A B' := by
  ext ij rs; simp [lr, leftRight, mul_add]

lemma lr_zero_l (B : MOp n) : lr (0 : MOp n) B = 0 := by ext ij rs; simp [lr, leftRight]

lemma lr_zero_r (A : MOp n) : lr A (0 : MOp n) = 0 := by ext ij rs; simp [lr, leftRight]

lemma hamSuper_add (A B : MOp n) : hamSuper (A + B) = hamSuper A + hamSuper B := by
  unfold hamSuper; rw [lr_add_left, lr_add_right, ← smul_add]; congr 1; abel

lemma hamSuper_zero' : hamSuper (0 : MOp n) = 0 := by
  unfold hamSuper; rw [lr_zero_l, lr_zero_r, sub_zero, smul_zero]

lemma termSuper_zTD (e : Finset (Fin n)) : termSuper e zTD = 0 := by
  unfold termSuper termHam zTD
  simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  exact hamSuper_zero'

lemma termSuper_merge (e : Finset (Fin n)) (τ₁ τ₂ : TermData n) :
    termSuper e (mergeTD τ₁ τ₂) = termSuper e τ₁ + termSuper e τ₂ := by
  have hH : termHam e (mergeTD τ₁ τ₂) = termHam e τ₁ + termHam e τ₂ := by
    unfold termHam mergeTD
    simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  have hJ1 : ∀ a : Fin τ₁.r, termJump e (mergeTD τ₁ τ₂) (Fin.castAdd τ₂.r a) = termJump e τ₁ a := by
    intro a; unfold termJump mergeTD; simp
  have hJ2 : ∀ a : Fin τ₂.r, termJump e (mergeTD τ₁ τ₂) (Fin.natAdd τ₁.r a) = termJump e τ₂ a := by
    intro a; unfold termJump mergeTD; simp
  unfold termSuper
  rw [hH, hamSuper_add]
  have hsum := Fin.sum_univ_add (a := τ₁.r) (b := τ₂.r) (fun a : Fin (τ₁.r + τ₂.r) =>
    lr (termJump e (mergeTD τ₁ τ₂) a) (termJump e (mergeTD τ₁ τ₂) a)ᴴ -
      (1 / 2 : ℂ) • (lr ((termJump e (mergeTD τ₁ τ₂) a)ᴴ * termJump e (mergeTD τ₁ τ₂) a) 1 +
        lr 1 ((termJump e (mergeTD τ₁ τ₂) a)ᴴ * termJump e (mergeTD τ₁ τ₂) a)))
  simp only [hJ1, hJ2] at hsum
  change hamSuper (termHam e τ₁) + hamSuper (termHam e τ₂) + ∑ a : Fin (τ₁.r + τ₂.r), _ = _
  rw [hsum]
  abel

/-- Merge a list of terms. -/
def foldTD (l : List (TermData n)) : TermData n := l.foldr mergeTD zTD

lemma termSuper_fold (e : Finset (Fin n)) (l : List (TermData n)) :
    termSuper e (foldTD l) = (l.map (termSuper e)).sum := by
  induction l with
  | nil => simp [foldTD, termSuper_zTD]
  | cons τ l ih =>
    simp only [foldTD, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [termSuper_merge, ih]

end Merge

section ValidOn

variable {n : ℕ}

lemma mem_paulisOnNI (R : Finset (Fin n)) (P : Pauli n) :
    P ∈ paulisOnNI R ↔ support P ⊆ R ∧ P ≠ 0 := by
  simp [paulisOnNI, paulisOn]

lemma termHam_inter (e B : Finset (Fin n)) (τ : TermData n) :
    termHam (e ∩ B) (restrictTD B τ) = termHam e (restrictTD B τ) := by
  unfold termHam
  apply Finset.sum_subset
  · intro P hP
    rw [mem_paulisOnNI] at hP ⊢
    exact ⟨hP.1.trans Finset.inter_subset_left, hP.2⟩
  · intro P hP hPn
    rw [mem_paulisOnNI] at hP hPn
    have hB : ¬ support P ⊆ B := fun h => hPn ⟨Finset.subset_inter hP.1 h, hP.2⟩
    simp [restrictTD, hB]

lemma termJump_inter (e B : Finset (Fin n)) (τ : TermData n) (a : Fin (restrictTD B τ).r) :
    termJump (e ∩ B) (restrictTD B τ) a = termJump e (restrictTD B τ) a := by
  unfold termJump
  apply Finset.sum_subset
  · intro P hP
    rw [mem_paulisOnNI] at hP ⊢
    exact ⟨hP.1.trans Finset.inter_subset_left, hP.2⟩
  · intro P hP hPn
    rw [mem_paulisOnNI] at hP hPn
    have hB : ¬ support P ⊆ B := fun h => hPn ⟨Finset.subset_inter hP.1 h, hP.2⟩
    simp [restrictTD, hB]

lemma termSuper_inter (e B : Finset (Fin n)) (τ : TermData n) :
    termSuper (e ∩ B) (restrictTD B τ) = termSuper e (restrictTD B τ) := by
  unfold termSuper
  simp only [termHam_inter, termJump_inter]

lemma validOn (k : ℕ) (B : Finset (Fin n)) (D : Decomp n) :
    IsValidOn k B (genK k (fun e => restrictTD B (D e))) := by
  classical
  let D' : Decomp n := fun e' => if e' ⊆ B then
    foldTD ((((regions n k).filter (fun e => e ∩ B = e')).toList).map (fun e => restrictTD B (D e)))
    else zTD
  have hterm : ∀ e', termSuper e' (D' e') = if e' ⊆ B then
      ∑ e ∈ (regions n k).filter (fun e => e ∩ B = e'), termSuper e (restrictTD B (D e)) else 0 := by
    intro e'
    simp only [D']
    by_cases h : e' ⊆ B
    · rw [if_pos h, if_pos h, termSuper_fold, List.map_map, Finset.sum_map_toList]
      apply Finset.sum_congr rfl; intro e he
      simp only [Finset.mem_filter] at he
      simp only [Function.comp]
      rw [← he.2, termSuper_inter]
    · rw [if_neg h, if_neg h, termSuper_zTD]
  refine ⟨D', ?_, ?_⟩
  · unfold genK
    simp only [Decomp.term]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    apply Finset.sum_fiberwise_of_maps_to
    intro e he
    simp only [regions, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨(Finset.card_le_card Finset.inter_subset_left).trans he, Finset.inter_subset_right⟩
  · intro e' _ hne
    by_contra h
    apply hne
    simp only [Decomp.term]
    rw [hterm, if_neg h]

end ValidOn

section Norm22

variable {n : ℕ}

lemma hsNorm_eqF (X : MOp n) :
    hsNorm X = @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup (m := Qubits n) (n := Qubits n)
      (α := ℂ)).toNorm X := by
  rw [@Matrix.frobenius_norm_def (Qubits n) (Qubits n) ℂ _ _ _ X, hsNorm, Real.sqrt_eq_rpow]
  congr 1
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [Complex.normSq_eq_norm_sq, Real.rpow_two]

lemma hsNorm_nonneg' (X : MOp n) : 0 ≤ hsNorm X := Real.sqrt_nonneg _

lemma hsNorm_add_le' (X Y : MOp n) : hsNorm (X + Y) ≤ hsNorm X + hsNorm Y := by
  letI := Matrix.frobeniusNormedAddCommGroup (m := Qubits n) (n := Qubits n) (α := ℂ)
  simp only [hsNorm_eqF]
  exact norm_add_le X Y

lemma hsNorm_pos'' (X : MOp n) (hX : X ≠ 0) : 0 < hsNorm X := by
  letI := Matrix.frobeniusNormedAddCommGroup (m := Qubits n) (n := Qubits n) (α := ℂ)
  simp only [hsNorm_eqF]
  exact norm_pos_iff.mpr hX

lemma entry_le (X : MOp n) (r t : Qubits n) : ‖X r t‖ ≤ hsNorm X := by
  unfold hsNorm
  rw [← Real.sqrt_sq (norm_nonneg (X r t))]
  apply Real.sqrt_le_sqrt
  rw [← Complex.normSq_eq_norm_sq]
  calc Complex.normSq (X r t) ≤ ∑ j, Complex.normSq (X r j) :=
        Finset.single_le_sum (f := fun j => Complex.normSq (X r j)) (fun j _ => Complex.normSq_nonneg _)
          (Finset.mem_univ t)
    _ ≤ ∑ i, ∑ j, Complex.normSq (X i j) :=
        Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (X i j))
          (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)) (Finset.mem_univ r)

lemma hsNorm_smul' (c : ℂ) (X : MOp n) : hsNorm (c • X) = ‖c‖ * hsNorm X := by
  letI := Matrix.frobeniusNormedAddCommGroup (m := Qubits n) (n := Qubits n) (α := ℂ)
  letI := Matrix.frobeniusNormedSpace (m := Qubits n) (n := Qubits n) (R := ℂ) (α := ℂ)
  simp only [hsNorm_eqF]
  exact norm_smul c X

lemma hsNorm_sum_le' {ι : Type*} (s : Finset ι) (f : ι → MOp n) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  letI := Matrix.frobeniusNormedAddCommGroup (m := Qubits n) (n := Qubits n) (α := ℂ)
  simp only [hsNorm_eqF]
  exact norm_sum_le _ _

lemma app_bound (K : SOp n) : ∃ M : ℝ, ∀ X : MOp n, hsNorm (app K X) ≤ M * hsNorm X := by
  let Kc : Qubits n → Qubits n → MOp n := fun r t => fun i j => K (i, j) (r, t)
  refine ⟨∑ r, ∑ t, hsNorm (Kc r t), fun X => ?_⟩
  have hdecomp : app K X = ∑ r, ∑ t, X r t • Kc r t := by
    ext i j
    simp only [app, applySuper, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Kc]
    apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro t _
    show K (i, j) (r, t) * X r t = X r t * K (i, j) (r, t)
    ring
  rw [hdecomp]
  calc hsNorm (∑ r, ∑ t, X r t • Kc r t) ≤ ∑ r, hsNorm (∑ t, X r t • Kc r t) := hsNorm_sum_le' _ _
    _ ≤ ∑ r, ∑ t, hsNorm (X r t • Kc r t) :=
        Finset.sum_le_sum (fun r _ => hsNorm_sum_le' _ _)
    _ = ∑ r, ∑ t, ‖X r t‖ * hsNorm (Kc r t) := by simp_rw [hsNorm_smul']
    _ ≤ ∑ r, ∑ t, hsNorm X * hsNorm (Kc r t) := by
        apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro t _
        exact mul_le_mul_of_nonneg_right (entry_le X r t) (hsNorm_nonneg' _)
    _ = (∑ r, ∑ t, hsNorm (Kc r t)) * hsNorm X := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring

lemma ratio_bdd (K : SOp n) :
    BddAbove {r : ℝ | ∃ X : MOp n, X ≠ 0 ∧ r = hsNorm (app K X) / hsNorm X} := by
  obtain ⟨M, hM⟩ := app_bound K
  refine ⟨M, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  rw [div_le_iff₀ (hsNorm_pos'' X hX)]
  exact hM X

lemma norm22_nonneg (K : SOp n) : 0 ≤ norm22 K := by
  unfold norm22
  apply Real.sSup_nonneg
  rintro r ⟨X, hX, rfl⟩
  exact div_nonneg (hsNorm_nonneg' _) (hsNorm_nonneg' _)

lemma app_le_norm22 (K : SOp n) (X : MOp n) : hsNorm (app K X) ≤ norm22 K * hsNorm X := by
  by_cases hX : X = 0
  · subst hX
    have : app K (0 : MOp n) = 0 := by ext a b; simp [app, applySuper]
    rw [this]
    simp [hsNorm]
  · have h := le_csSup (ratio_bdd K) ⟨X, hX, rfl⟩
    rw [div_le_iff₀ (hsNorm_pos'' X hX)] at h
    exact h

lemma norm22_le' (L : SOp n) (c : ℝ) (h : ∀ X : MOp n, hsNorm (app L X) ≤ c * hsNorm X) :
    norm22 L ≤ c := by
  unfold norm22
  apply csSup_le
  · exact ⟨_, 1, one_ne_zero, rfl⟩
  · rintro r ⟨X, hX, rfl⟩
    rw [div_le_iff₀ (hsNorm_pos'' X hX)]
    exact h X

lemma norm22_add_le (K K' : SOp n) : norm22 (K + K') ≤ norm22 K + norm22 K' := by
  apply norm22_le'
  intro X
  have hadd : app (K + K') X = app K X + app K' X := by
    ext a b; simp only [app, applySuper, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hadd]
  calc hsNorm (app K X + app K' X) ≤ hsNorm (app K X) + hsNorm (app K' X) := hsNorm_add_le' _ _
    _ ≤ norm22 K * hsNorm X + norm22 K' * hsNorm X :=
        add_le_add (app_le_norm22 K X) (app_le_norm22 K' X)
    _ = _ := by ring

lemma norm22_zero_le : norm22 (0 : SOp n) ≤ 0 := by
  apply norm22_le'
  intro X
  have : app (0 : SOp n) X = 0 := by ext a b; simp [app, applySuper]
  rw [this]; simp [hsNorm]

lemma norm22_sum_le {ι : Type*} (s : Finset ι) (f : ι → SOp n) :
    norm22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using norm22_zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm22_add_le _ _).trans (add_le_add le_rfl ih)

lemma adj_add (A B : SOp n) : adjHS (A + B) = adjHS A + adjHS B := by
  unfold adjHS; exact Matrix.conjTranspose_add _ _

lemma adj_sum' {ι : Type*} (s : Finset ι) (f : ι → SOp n) :
    adjHS (∑ i ∈ s, f i) = ∑ i ∈ s, adjHS (f i) := by
  unfold adjHS; exact Matrix.conjTranspose_sum _ _

lemma hamSuper_sum {ι : Type*} (s : Finset ι) (f : ι → MOp n) :
    hamSuper (∑ i ∈ s, f i) = ∑ i ∈ s, hamSuper (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hamSuper_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hamSuper_add, ih]

/-- The norm of a generator is at most the sum of the norms of its elementary pieces. -/
lemma norm22_genHG_le (x : CoeffArray n) :
    norm22 (adjHS (genHG x)) ≤
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0), norm22 (adjHS (hamSuper (x.1 P • pm P))) +
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
        ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), norm22 (adjHS (x.2 P Q • dissBasis P Q)) := by
  unfold genHG
  rw [adj_add, hamSuper_sum, adj_sum', adj_sum']
  refine (norm22_add_le _ _).trans (add_le_add (norm22_sum_le _ _) ?_)
  refine (norm22_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  rw [adj_sum']
  exact norm22_sum_le _ _

end Norm22

section OneTerm

variable {n : ℕ}

/-- The decomposition consisting of the single term on `e`. -/
def oneTerm (D : Decomp n) (e : Finset (Fin n)) : Decomp n := fun e' => if e' = e then D e else zTD

lemma termSuper_rz (e' B : Finset (Fin n)) : termSuper e' (restrictTD B (zTD : TermData n)) = 0 := by
  unfold termSuper termHam restrictTD zTD
  simp only [ite_self, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  exact hamSuper_zero'

lemma genK_oneTerm (k : ℕ) (D : Decomp n) (e : Finset (Fin n)) (he : e ∈ regions n k) :
    genK k (oneTerm D e) = termSuper e (D e) := by
  unfold genK
  simp only [Decomp.term, oneTerm]
  have : ∀ e', termSuper e' (if e' = e then D e else zTD) = if e' = e then termSuper e (D e) else 0 := by
    intro e'
    by_cases h : e' = e
    · subst h; simp
    · rw [if_neg h, if_neg h, termSuper_zTD]
  simp_rw [this]
  rw [Finset.sum_ite_eq' (regions n k) e, if_pos he]

lemma genK_oneTerm_restrict (k : ℕ) (B : Finset (Fin n)) (D : Decomp n) (e : Finset (Fin n))
    (he : e ∈ regions n k) :
    genK k (fun e' => restrictTD B (oneTerm D e e')) = termSuper e (restrictTD B (D e)) := by
  unfold genK
  simp only [Decomp.term, oneTerm]
  have : ∀ e', termSuper e' (restrictTD B (if e' = e then D e else zTD)) =
      if e' = e then termSuper e (restrictTD B (D e)) else 0 := by
    intro e'
    by_cases h : e' = e
    · subst h; simp
    · rw [if_neg h, if_neg h, termSuper_rz]
  simp_rw [this]
  rw [Finset.sum_ite_eq' (regions n k) e, if_pos he]

lemma genHG_zero : genHG (((fun _ => 0), fun _ _ => 0) : CoeffArray n) = 0 := by
  unfold genHG
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  exact hamSuper_zero'

lemma restrict_zero (k : ℕ) (B : Finset (Fin n)) (D : Decomp n) (e : Finset (Fin n))
    (he : e ∈ regions n k) (h0 : termSuper e (D e) = 0) : termSuper e (restrictTD B (D e)) = 0 := by
  have h1 : genHG (hamCoeffs k (oneTerm D e), kossak k (oneTerm D e)) =
      genHG (((fun _ => 0), fun _ _ => 0) : CoeffArray n) := by
    rw [← genK_eq, genK_oneTerm k D e he, h0, genHG_zero]
  obtain ⟨hh, hk⟩ := genHG_inj k _ _ h1
  rw [← genK_oneTerm_restrict k B D e he, genK_eq, ← genHG_zero (n := n)]
  apply genHG_congr
  · intro P hP
    simp only
    rw [hc_restrict]
    split_ifs
    · exact hh P hP
    · rfl
  · intro P Q hP hQ
    simp only
    rw [ks_restrict]
    split_ifs
    · exact hk P Q hP hQ
    · rfl

lemma hc_one_supp (k : ℕ) (D : Decomp n) (e : Finset (Fin n)) (P : Pauli n)
    (h : hamCoeffs k (oneTerm D e) P ≠ 0) : support P ⊆ e ∧ P ≠ 0 := by
  unfold hamCoeffs at h
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hm : P ∈ paulisOnNI e'
  · rw [if_pos hm] at he'
    by_cases hee : e' = e
    · subst hee; exact (mem_paulisOnNI _ _).mp hm
    · exfalso; apply he'
      simp [oneTerm, hee, zTD]
  · rw [if_neg hm] at he'; exact absurd rfl he'

lemma ks_one_supp (k : ℕ) (D : Decomp n) (e : Finset (Fin n)) (P Q : Pauli n)
    (h : kossak k (oneTerm D e) P Q ≠ 0) :
    support P ⊆ e ∧ support Q ⊆ e ∧ P ≠ 0 ∧ Q ≠ 0 := by
  unfold kossak at h
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hm : P ∈ paulisOnNI e' ∧ Q ∈ paulisOnNI e'
  · rw [if_pos hm] at he'
    by_cases hee : e' = e
    · subst hee
      obtain ⟨h1, h2⟩ := hm
      rw [mem_paulisOnNI] at h1 h2
      exact ⟨h1.1, h2.1, h1.2, h2.2⟩
    · exfalso; apply he'
      have hr : (oneTerm D e e').r = 0 := by simp [oneTerm, hee, zTD]
      haveI : IsEmpty (Fin (oneTerm D e e').r) := by rw [hr]; infer_instance
      simp [Finset.univ_eq_empty]
  · rw [if_neg hm] at he'; exact absurd rfl he'

end OneTerm

section NormBound

variable {n : ℕ}

lemma support_nonempty_of_ne {P : Pauli n} (hP : P ≠ 0) : (support P).Nonempty := by
  obtain ⟨i, hi⟩ : ∃ i, P i ≠ 0 := by
    by_contra h; push_neg at h; exact hP (funext h)
  exact ⟨i, by simp [support, hi]⟩

lemma locNorm_nonneg (k : ℕ) (x : CoeffArray n) : 0 ≤ locNorm k x := by
  unfold locNorm
  apply Real.iSup_nonneg; intro j
  exact add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

lemma loc_lower (k : ℕ) (e : Finset (Fin n)) (he : e.card ≤ k) (x : CoeffArray n)
    (h1 : ∀ P, x.1 P ≠ 0 → support P ⊆ e ∧ P ≠ 0)
    (h2 : ∀ P Q, x.2 P Q ≠ 0 → support P ⊆ e ∧ support Q ⊆ e ∧ P ≠ 0 ∧ Q ≠ 0) :
    ∑ P ∈ hIdx n k, ‖x.1 P‖ + ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2‖ ≤ k * locNorm k (dblH x) := by
  have hP : ∀ P ∈ hIdx n k, ‖x.1 P‖ ≤
      ∑ j ∈ e, (if j ∈ support P then ‖(dblH x).1 P‖ else 0) := by
    intro P _
    by_cases h0 : x.1 P = 0
    · rw [h0, norm_zero]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp)
    · obtain ⟨hs, hne⟩ := h1 P h0
      obtain ⟨j, hj⟩ := support_nonempty_of_ne hne
      calc ‖x.1 P‖ ≤ ‖(dblH x).1 P‖ := by
            simp only [dblH, norm_mul]
            have : ‖(2 : ℂ)‖ = 2 := by simp
            rw [this]; linarith [norm_nonneg (x.1 P)]
        _ = if j ∈ support P then ‖(dblH x).1 P‖ else 0 := by rw [if_pos hj]
        _ ≤ ∑ j ∈ e, (if j ∈ support P then ‖(dblH x).1 P‖ else 0) :=
            Finset.single_le_sum (f := fun j => if j ∈ support P then ‖(dblH x).1 P‖ else 0)
              (fun j _ => by split_ifs <;> simp) (hs hj)
  have hG : ∀ v ∈ GIdx n k, ‖x.2 v.1 v.2‖ ≤
      ∑ j ∈ e, (if j ∈ suppPair v.1 v.2 then ‖(dblH x).2 v.1 v.2‖ else 0) := by
    intro v _
    by_cases h0 : x.2 v.1 v.2 = 0
    · rw [h0, norm_zero]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp)
    · obtain ⟨hs1, hs2, hne, _⟩ := h2 v.1 v.2 h0
      obtain ⟨j, hj⟩ := support_nonempty_of_ne hne
      have hj' : j ∈ suppPair v.1 v.2 := by unfold suppPair; exact Finset.mem_union_left _ hj
      calc ‖x.2 v.1 v.2‖ = ‖(dblH x).2 v.1 v.2‖ := by simp [dblH]
        _ = if j ∈ suppPair v.1 v.2 then ‖(dblH x).2 v.1 v.2‖ else 0 := by rw [if_pos hj']
        _ ≤ ∑ j ∈ e, (if j ∈ suppPair v.1 v.2 then ‖(dblH x).2 v.1 v.2‖ else 0) :=
            Finset.single_le_sum (f := fun j => if j ∈ suppPair v.1 v.2 then ‖(dblH x).2 v.1 v.2‖ else 0)
              (fun j _ => by split_ifs <;> simp) (hs1 hj)
  calc ∑ P ∈ hIdx n k, ‖x.1 P‖ + ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2‖
      ≤ ∑ P ∈ hIdx n k, ∑ j ∈ e, (if j ∈ support P then ‖(dblH x).1 P‖ else 0) +
        ∑ v ∈ GIdx n k, ∑ j ∈ e, (if j ∈ suppPair v.1 v.2 then ‖(dblH x).2 v.1 v.2‖ else 0) :=
        add_le_add (Finset.sum_le_sum hP) (Finset.sum_le_sum hG)
    _ = ∑ j ∈ e, ((∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), ‖(dblH x).1 P‖) +
          ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖(dblH x).2 v.1 v.2‖) := by
        rw [Finset.sum_comm, Finset.sum_comm (s := GIdx n k), ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_filter, Finset.sum_filter]
    _ ≤ ∑ j ∈ e, locNorm k (dblH x) := by
        apply Finset.sum_le_sum; intro j _
        unfold locNorm
        exact le_ciSup (f := fun j : Fin n => (∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P),
          ‖(dblH x).1 P‖) + ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2),
            ‖(dblH x).2 v.1 v.2‖) (Set.finite_range _).bddAbove j
    _ = e.card * locNorm k (dblH x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ k * locNorm k (dblH x) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast he) (locNorm_nonneg _ _)

end NormBound

section Main

variable {n : ℕ}

lemma norm_restrict_le (k : ℕ) (B : Finset (Fin n)) (D : Decomp n) (e : Finset (Fin n))
    (he : e ∈ regions n k) :
    norm22 (adjHS (termSuper e (restrictTD B (D e)))) ≤
      2 * k * (16 ^ k - 1) * norm22 (adjHS (termSuper e (D e))) := by
  have hcard : e.card ≤ k := by simpa [regions] using he
  set x : CoeffArray n := (hamCoeffs k (oneTerm D e), kossak k (oneTerm D e)) with hx
  set xr : CoeffArray n := (hamCoeffs k (fun e' => restrictTD B (oneTerm D e e')),
    kossak k (fun e' => restrictTD B (oneTerm D e e'))) with hxr
  have hxr1 : ∀ P, xr.1 P = if support P ⊆ B then x.1 P else 0 :=
    fun P => hc_restrict k B (oneTerm D e) P
  have hxr2 : ∀ P Q, xr.2 P Q = if support P ⊆ B ∧ support Q ⊆ B then x.2 P Q else 0 :=
    fun P Q => ks_restrict k B (oneTerm D e) P Q
  have hle1 : ∀ P, ‖xr.1 P‖ ≤ ‖x.1 P‖ := by
    intro P; rw [hxr1]; split_ifs <;> simp
  have hle2 : ∀ P Q, ‖xr.2 P Q‖ ≤ ‖x.2 P Q‖ := by
    intro P Q; rw [hxr2]; split_ifs <;> simp
  have hs1 : ∀ P, x.1 P ≠ 0 → support P ⊆ e ∧ P ≠ 0 := hc_one_supp k D e
  have hs2 : ∀ P Q, x.2 P Q ≠ 0 → support P ⊆ e ∧ support Q ⊆ e ∧ P ≠ 0 ∧ Q ≠ 0 :=
    ks_one_supp k D e
  have hs1r : ∀ P, xr.1 P ≠ 0 → support P ⊆ e ∧ P ≠ 0 := by
    intro P h
    apply hs1 P
    intro h0; apply h; rw [hxr1, h0]; simp
  have hs2r : ∀ P Q, xr.2 P Q ≠ 0 → support P ⊆ e ∧ support Q ⊆ e ∧ P ≠ 0 ∧ Q ≠ 0 := by
    intro P Q h
    apply hs2 P Q
    intro h0; apply h; rw [hxr2, h0]; simp
  obtain ⟨hham, hdiss, -⟩ := (RobustLindbladLearn.lemma_4_1 n k).1 xr (locNorm k xr)
    (fun P _ h => by
      unfold weight; exact (Finset.card_le_card (hs1r P h).1).trans hcard)
    (fun P Q _ _ h => by
      obtain ⟨a, b, _, _⟩ := hs2r P Q h
      unfold suppPair; exact (Finset.card_le_card (Finset.union_subset a b)).trans hcard)
    le_rfl
  have hterm : termSuper e (restrictTD B (D e)) = genHG xr := by
    rw [← genK_oneTerm_restrict k B D e he, genK_eq]
  have hA : ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
      norm22 (adjHS (hamSuper (xr.1 P • pm P))) ≤ 2 * ∑ P ∈ hIdx n k, ‖x.1 P‖ := by
    calc _ ≤ ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0), 2 * ‖xr.1 P‖ :=
          Finset.sum_le_sum (fun P hP => (hham P (by simpa using hP)).2.2)
      _ = ∑ P ∈ hIdx n k, 2 * ‖xr.1 P‖ := by
          symm
          apply Finset.sum_subset
          · intro P hP
            simp only [hIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
            exact hP.1
          · intro P hP hPn
            have : xr.1 P = 0 := by
              by_contra h
              apply hPn
              simp only [hIdx, Finset.mem_filter, Finset.mem_univ, true_and]
              obtain ⟨hs, hne⟩ := hs1r P h
              exact ⟨hne, (Finset.card_le_card hs).trans hcard⟩
            rw [this, norm_zero, mul_zero]
      _ ≤ ∑ P ∈ hIdx n k, 2 * ‖x.1 P‖ :=
          Finset.sum_le_sum (fun P _ => by linarith [hle1 P])
      _ = 2 * ∑ P ∈ hIdx n k, ‖x.1 P‖ := by rw [Finset.mul_sum]
  have hB : ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
      ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), norm22 (adjHS (xr.2 P Q • dissBasis P Q)) ≤
      2 * ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2‖ := by
    calc _ ≤ ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
          ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), 2 * ‖xr.2 P Q‖ :=
          Finset.sum_le_sum (fun P hP => Finset.sum_le_sum (fun Q hQ =>
            (hdiss P Q (by simpa using hP) (by simpa using hQ)).2.2))
      _ = ∑ v ∈ (Finset.univ.filter (fun P : Pauli n => P ≠ 0)) ×ˢ
            (Finset.univ.filter (fun Q : Pauli n => Q ≠ 0)), 2 * ‖xr.2 v.1 v.2‖ :=
          (Finset.sum_product' _ _ (fun P Q => 2 * ‖xr.2 P Q‖)).symm
      _ = ∑ v ∈ GIdx n k, 2 * ‖xr.2 v.1 v.2‖ := by
          symm
          apply Finset.sum_subset
          · intro v hv
            simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hv.1, hv.2.1⟩
          · intro v hv hvn
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have : xr.2 v.1 v.2 = 0 := by
              by_contra h
              apply hvn
              simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and]
              obtain ⟨a, b, _, _⟩ := hs2r v.1 v.2 h
              refine ⟨hv.1, hv.2, ?_⟩
              unfold suppPair; exact (Finset.card_le_card (Finset.union_subset a b)).trans hcard
            rw [this, norm_zero, mul_zero]
      _ ≤ ∑ v ∈ GIdx n k, 2 * ‖x.2 v.1 v.2‖ :=
          Finset.sum_le_sum (fun v _ => by linarith [hle2 v.1 v.2])
      _ = 2 * ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2‖ := by rw [Finset.mul_sum]
  have hup : norm22 (adjHS (termSuper e (restrictTD B (D e)))) ≤
      2 * (∑ P ∈ hIdx n k, ‖x.1 P‖ + ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2‖) := by
    rw [hterm]
    refine (norm22_genHG_le xr).trans ?_
    linarith
  have hlow := loc_lower k e hcard x hs1 hs2
  have hcoef : locNorm k (dblH (coeffs (genK k (oneTerm D e)))) = locNorm k (dblH x) := by
    rw [genK_eq]
    unfold locNorm
    congr 1; funext j
    congr 1
    · apply Finset.sum_congr rfl; intro P hP
      simp only [Finset.mem_filter, hIdx, Finset.mem_univ, true_and] at hP
      simp only [dblH]
      rw [coeffs_genHG_h _ P hP.1.1]
    · apply Finset.sum_congr rfl; intro v hv
      simp only [Finset.mem_filter, GIdx, Finset.mem_univ, true_and] at hv
      simp only [dblH]
      rw [coeffs_genHG_G _ _ _ hv.1.1 hv.1.2.1]
  have h41 := (RobustLindbladLearn.lemma_4_1 n k).2 (oneTerm D e)
  rw [hcoef] at h41
  have halpha : alphaD k (oneTerm D e) ≤ norm22 (adjHS (termSuper e (D e))) := by
    unfold alphaD
    apply Real.iSup_le _ (norm22_nonneg _)
    intro u
    simp only [Decomp.term, oneTerm]
    have hadj0 : adjHS (0 : SOp n) = 0 := by unfold adjHS; exact Matrix.conjTranspose_zero
    calc _ ≤ ∑ e' ∈ (regions n k).filter (fun e' => u ∈ e'),
          (if e' = e then norm22 (adjHS (termSuper e (D e))) else 0) := by
          apply Finset.sum_le_sum; intro e' _
          by_cases h : e' = e
          · subst h; simp
          · rw [if_neg h, if_neg h, termSuper_zTD, hadj0]; exact norm22_zero_le
      _ ≤ norm22 (adjHS (termSuper e (D e))) := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact norm22_nonneg _
  have h16 : (0 : ℝ) ≤ 16 ^ k - 1 := by
    have : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc norm22 (adjHS (termSuper e (restrictTD B (D e))))
      ≤ 2 * (∑ P ∈ hIdx n k, ‖x.1 P‖ + ∑ v ∈ GIdx n k, ‖x.2 v.1 v.2‖) := hup
    _ ≤ 2 * (k * locNorm k (dblH x)) := by linarith
    _ ≤ 2 * (k * ((16 ^ k - 1) * alphaD k (oneTerm D e))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left h41 hk0
    _ ≤ 2 * (k * ((16 ^ k - 1) * norm22 (adjHS (termSuper e (D e))))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hk0
        exact mul_le_mul_of_nonneg_left halpha h16
    _ = 2 * k * (16 ^ k - 1) * norm22 (adjHS (termSuper e (D e))) := by ring

end Main

end RL81

open RL81 in
/-- Lemma 8.1 (Local coefficient restrictions), arXiv:2606.23652v2, p. 44. Fix `k`. There is
`C_k < ∞` (depending only on `k`) such that for every `n`, every local-positive `k`-local
decomposition `L = Σ_e L_e` (local Hamiltonians `H_e`, Kossakowski blocks `X^e ⪰ 0` given by the
jump operators) and every `B ⊆ [n]`: `L^can_B` is a valid `k`-local Lindblad generator, admits a
positive decomposition on subsets of `B` of cardinality at most `k`, and equals the sum of the
restricted terms `L^B_e` (Hamiltonian coefficients and principal Kossakowski submatrices
`X^{e,B}` supported in `B`); the restrictions are consistent, `(L^can_C)^can_B = L^can_B` for
`B ⊆ C`; and if the decomposition is geometrically `(k, r₀)`-local with weighted strength at most
`ᾱ`, the induced decomposition `{L^B_e}` (term `L^B_e` on `e ∩ B`) has range at most `r₀` and
weighted interaction strength at most `C_k ᾱ`. -/
theorem solution (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ (n : ℕ) (D : Decomp n) (B : Finset (Fin n)),
      (IsValidK k (canRestrict B (genK k D)) ∧ IsValidOn k B (canRestrict B (genK k D)) ∧
        genK k (fun e => restrictTD B (D e)) = canRestrict B (genK k D)) ∧
      (∀ B' : Finset (Fin n), B ⊆ B' →
        canRestrict B (canRestrict B' (genK k D)) = canRestrict B (genK k D)) ∧
      ∀ (μ : SiteMetric n) (r0 abar : ℝ), GeoLocal μ k r0 D → alphaD k D ≤ abar →
        (∀ e ∈ regions n k, termSuper e (restrictTD B (D e)) ≠ 0 → DiamLE μ (e ∩ B) r0) ∧
        ∀ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e ∩ B),
          norm22 (adjHS (termSuper e (restrictTD B (D e)))) ≤ Ck * abar := by
  have h16 : (0 : ℝ) ≤ 16 ^ k - 1 := by
    have : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨2 * k * (16 ^ k - 1) + 1, by positivity, fun n D B => ⟨⟨⟨_, restrict_genK k B D⟩, ?_,
    restrict_genK k B D⟩, fun B' hBB => restrict_idem B B' hBB _, ?_⟩⟩
  · rw [← restrict_genK k B D]
    exact validOn k B D
  · intro μ r0 abar hgeo hα
    refine ⟨?_, ?_⟩
    · intro e he hne
      have hDe : D.term e ≠ 0 := fun h0 => hne (restrict_zero k B D e he h0)
      have hdiam := hgeo e he hDe
      intro x hx y hy
      exact hdiam x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy)
    · intro u
      have hαnn : 0 ≤ alphaD k D := by
        unfold alphaD
        apply Real.iSup_nonneg; intro v
        exact Finset.sum_nonneg (fun e _ => norm22_nonneg _)
      have hsum : ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (D.term e)) ≤
          alphaD k D := by
        unfold alphaD
        exact le_ciSup (f := fun v : Fin n => ∑ e ∈ (regions n k).filter (fun e => v ∈ e),
          norm22 (adjHS (D.term e))) (Set.finite_range _).bddAbove u
      calc ∑ e ∈ (regions n k).filter (fun e => u ∈ e ∩ B),
            norm22 (adjHS (termSuper e (restrictTD B (D e))))
          ≤ ∑ e ∈ (regions n k).filter (fun e => u ∈ e ∩ B),
            2 * k * (16 ^ k - 1) * norm22 (adjHS (D.term e)) := by
            apply Finset.sum_le_sum; intro e he
            simp only [Finset.mem_filter] at he
            exact norm_restrict_le k B D e he.1
        _ ≤ ∑ e ∈ (regions n k).filter (fun e => u ∈ e),
            2 * k * (16 ^ k - 1) * norm22 (adjHS (D.term e)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro e he
              simp only [Finset.mem_filter] at he ⊢
              exact ⟨he.1, Finset.mem_of_mem_inter_left he.2⟩
            · intro e _ _
              exact mul_nonneg (by positivity) (norm22_nonneg _)
        _ = 2 * k * (16 ^ k - 1) * ∑ e ∈ (regions n k).filter (fun e => u ∈ e),
            norm22 (adjHS (D.term e)) := by rw [Finset.mul_sum]
        _ ≤ 2 * k * (16 ^ k - 1) * alphaD k D :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ (2 * k * (16 ^ k - 1) + 1) * abar := by
            have habar : 0 ≤ abar := hαnn.trans hα
            nlinarith [mul_le_mul_of_nonneg_left hα (by positivity : (0 : ℝ) ≤ 2 * k * (16 ^ k - 1))]
