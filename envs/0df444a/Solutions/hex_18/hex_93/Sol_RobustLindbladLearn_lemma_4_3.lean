-- Prove2me | solution 1 for RobustLindbladLearn.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:17:48.163718+00:00
-- url     : https://prove2.me/submissions/735f84c1-f8ba-43fa-b377-3b0f8e119ec4

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped BigOperators Matrix ComplexOrder Classical

namespace L43Aux

open LindbladTolerant.Testing RobustLindbladLearn

variable {n : ℕ}

lemma lr_add_left (A B C : MOp n) : lr (A + B) C = lr A C + lr B C := by
  ext ij rs; simp only [lr, leftRight, Matrix.add_apply, add_mul]

lemma lr_add_right (A B C : MOp n) : lr C (A + B) = lr C A + lr C B := by
  ext ij rs; simp only [lr, leftRight, Matrix.add_apply, mul_add]

lemma lr_smul_left (c : ℂ) (A C : MOp n) : lr (c • A) C = c • lr A C := by
  ext ij rs; simp only [lr, leftRight, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma lr_smul_right (c : ℂ) (A C : MOp n) : lr C (c • A) = c • lr C A := by
  ext ij rs; simp only [lr, leftRight, Matrix.smul_apply, smul_eq_mul]; ring

lemma lr_zero_left (C : MOp n) : lr (0 : MOp n) C = 0 := by
  ext ij rs; simp [lr, leftRight]

lemma lr_zero_right (C : MOp n) : lr C (0 : MOp n) = 0 := by
  ext ij rs; simp [lr, leftRight]

lemma hamSuper_add (A B : MOp n) : hamSuper (A + B) = hamSuper A + hamSuper B := by
  unfold hamSuper
  rw [lr_add_left, lr_add_right, ← smul_add]
  congr 1
  abel

lemma hamSuper_smul (c : ℂ) (A : MOp n) : hamSuper (c • A) = c • hamSuper A := by
  unfold hamSuper
  rw [lr_smul_left, lr_smul_right, ← smul_sub, smul_comm]

lemma hamSuper_zero : hamSuper (0 : MOp n) = 0 := by
  unfold hamSuper
  rw [lr_zero_left, lr_zero_right, sub_zero, smul_zero]

lemma hamSuper_sum (s : Finset (Pauli n)) (c : Pauli n → ℂ) :
    hamSuper (∑ P ∈ s, c P • pm P) = ∑ P ∈ s, c P • hamSuper (pm P) := by
  induction s using Finset.induction_on with
  | empty => simp [hamSuper_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hamSuper_add, hamSuper_smul, ih]


lemma hamSuper_finsum {ι : Type} (s : Finset ι) (f : ι → MOp n) :
    hamSuper (∑ i ∈ s, f i) = ∑ i ∈ s, hamSuper (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hamSuper_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hamSuper_add, ih]

lemma lr_sum_left {ι : Type} (s : Finset ι) (f : ι → MOp n) (C : MOp n) :
    lr (∑ i ∈ s, f i) C = ∑ i ∈ s, lr (f i) C := by
  induction s using Finset.induction_on with
  | empty => simp [lr_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lr_add_left, ih]

lemma lr_sum_right {ι : Type} (s : Finset ι) (f : ι → MOp n) (C : MOp n) :
    lr C (∑ i ∈ s, f i) = ∑ i ∈ s, lr C (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [lr_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lr_add_right, ih]

/-! ### Pauli matrices are Hermitian -/

lemma onePauli_herm (a : Fin 4) (x y : Bool) : star (onePauli a y x) = onePauli a x y := by
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli]

lemma pm_herm (P : Pauli n) : (pm P)ᴴ = pm P := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pm, pauliMatrix, star_prod, onePauli_herm]

/-! ### The dissipator of a single jump operator -/

lemma diss_expand (S : Finset (Pauli n)) (ℓ : Pauli n → ℂ) :
    lr (∑ P ∈ S, ℓ P • pm P) (∑ P ∈ S, ℓ P • pm P)ᴴ -
        (1 / 2 : ℂ) • (lr ((∑ P ∈ S, ℓ P • pm P)ᴴ * ∑ P ∈ S, ℓ P • pm P) 1 +
          lr 1 ((∑ P ∈ S, ℓ P • pm P)ᴴ * ∑ P ∈ S, ℓ P • pm P)) =
      ∑ P ∈ S, ∑ Q ∈ S, (ℓ P * star (ℓ Q)) • dissBasis P Q := by
  have hH : (∑ P ∈ S, ℓ P • pm P)ᴴ = ∑ Q ∈ S, star (ℓ Q) • pm Q := by
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro Q _
    rw [Matrix.conjTranspose_smul, pm_herm]
  have hM : (∑ Q ∈ S, star (ℓ Q) • pm Q) * (∑ P ∈ S, ℓ P • pm P) =
      ∑ P ∈ S, ∑ Q ∈ S, (ℓ P * star (ℓ Q)) • (pm Q * pm P) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro P _
    apply Finset.sum_congr rfl
    intro Q _
    rw [smul_mul_smul_comm, mul_comm (star (ℓ Q))]
  rw [hH, hM]
  unfold dissBasis
  simp only [lr_sum_left, lr_sum_right, lr_smul_left, lr_smul_right, smul_sub, smul_add,
    Finset.smul_sum, smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x x_1 => (star (ℓ x) * ℓ x_1) • lr (pm x_1) (pm x))]
  congr 1
  · apply Finset.sum_congr rfl; intro P _; apply Finset.sum_congr rfl; intro Q _; rw [mul_comm]
  · congr 1 <;>
    (apply Finset.sum_congr rfl; intro P _; apply Finset.sum_congr rfl; intro Q _; rw [mul_comm])

/-! ### Existence of the Pauli form -/

lemma sum_restrict {M : Type} [AddCommMonoid M] {S F : Finset (Pauli n)} (hSF : S ⊆ F)
    (g : Pauli n → M) : ∑ P ∈ S, g P = ∑ P ∈ F, if P ∈ S then g P else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSF]

lemma sum2_restrict {M : Type} [AddCommMonoid M] {S F : Finset (Pauli n)} (hSF : S ⊆ F)
    (g : Pauli n → Pauli n → M) :
    ∑ P ∈ S, ∑ Q ∈ S, g P Q = ∑ P ∈ F, ∑ Q ∈ F, if P ∈ S ∧ Q ∈ S then g P Q else 0 := by
  rw [sum_restrict hSF]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hP : P ∈ S
  · rw [if_pos hP, sum_restrict hSF]
    apply Finset.sum_congr rfl
    intro Q _
    by_cases hQ : Q ∈ S
    · rw [if_pos hQ, if_pos ⟨hP, hQ⟩]
    · rw [if_neg hQ, if_neg (fun h => hQ h.2)]
  · rw [if_neg hP]
    symm
    apply Finset.sum_eq_zero
    intro Q _
    rw [if_neg (fun h => hP h.1)]

lemma paulisOnNI_subset (e : Finset (Fin n)) :
    paulisOnNI e ⊆ Finset.univ.filter (fun P : Pauli n => P ≠ 0) := by
  intro P hP
  simp only [paulisOnNI, Finset.mem_filter] at hP
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hP.2

theorem existence (k : ℕ) (D : Decomp n) : genK k D = genHG (hamCoeffs k D, kossak k D) := by
  unfold genK Decomp.term genHG termSuper
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← hamSuper_finsum]
    congr 1
    unfold termHam hamCoeffs
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [sum_restrict (paulisOnNI_subset e)]
    apply Finset.sum_congr rfl
    intro P _
    split_ifs <;> simp
  · have h1 : ∀ e ∈ regions n k,
        (∑ a : Fin (D e).r, (lr (termJump e (D e) a) (termJump e (D e) a)ᴴ -
          (1 / 2 : ℂ) • (lr ((termJump e (D e) a)ᴴ * termJump e (D e) a) 1 +
            lr 1 ((termJump e (D e) a)ᴴ * termJump e (D e) a)))) =
        ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
          ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0),
            (if P ∈ paulisOnNI e ∧ Q ∈ paulisOnNI e then
              ∑ a : Fin (D e).r, (D e).jump a P * star ((D e).jump a Q) else 0) • dissBasis P Q := by
      intro e _
      have h2 : ∀ a : Fin (D e).r, (lr (termJump e (D e) a) (termJump e (D e) a)ᴴ -
          (1 / 2 : ℂ) • (lr ((termJump e (D e) a)ᴴ * termJump e (D e) a) 1 +
            lr 1 ((termJump e (D e) a)ᴴ * termJump e (D e) a))) =
          ∑ P ∈ paulisOnNI e, ∑ Q ∈ paulisOnNI e,
            ((D e).jump a P * star ((D e).jump a Q)) • dissBasis P Q := by
        intro a
        unfold termJump
        exact diss_expand (paulisOnNI e) ((D e).jump a)
      rw [Finset.sum_congr rfl (fun a _ => h2 a)]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun P _ => Finset.sum_comm)]
      simp only [← Finset.sum_smul]
      rw [sum2_restrict (paulisOnNI_subset e)]
      apply Finset.sum_congr rfl
      intro P _
      apply Finset.sum_congr rfl
      intro Q _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1]
    unfold kossak
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro P _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Q _
    rw [Finset.sum_smul]

/-! ### Orthogonality -/

/-- Frobenius pairing of matrices. -/
noncomputable def fr (X Y : MOp n) : ℂ := ∑ i, ∑ r, star (X i r) * Y i r

/-- Frobenius pairing of superoperators. -/
noncomputable def ip (g h : SOp n) : ℂ := ∑ ij, ∑ rs, star (g ij rs) * h ij rs

lemma onePauli_orth (a c : Fin 4) :
    ∑ x : Bool, ∑ y : Bool, star (onePauli a x y) * onePauli c x y = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;> simp [onePauli, Fintype.sum_bool] <;> ring_nf <;> simp

lemma fr_pauli (A C : Pauli n) : fr (pm A) (pm C) = if A = C then (2 : ℂ) ^ n else 0 := by
  unfold fr
  simp only [pm, pauliMatrix, star_prod, ← Finset.prod_mul_distrib]
  have h : (∑ i : Qubits n, ∑ r : Qubits n, ∏ t, star (onePauli (A t) (i t) (r t)) * onePauli (C t) (i t) (r t)) =
      ∏ t, ∑ x : Bool, ∑ y : Bool, star (onePauli (A t) x y) * onePauli (C t) x y := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h]
  simp only [onePauli_orth]
  by_cases hAC : A = C
  · subst hAC
    simp
  · rw [if_neg hAC]
    obtain ⟨t, ht⟩ : ∃ t, A t ≠ C t := by
      by_contra hc
      push Not at hc
      exact hAC (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg ht])

lemma pm_zero : pm (0 : Pauli n) = 1 := by
  ext x y
  simp only [pm, pauliMatrix, Pi.zero_apply, Matrix.one_apply]
  have : ∀ t, onePauli 0 (x t) (y t) = if x t = y t then 1 else 0 := by
    intro t; simp [onePauli]
  simp only [this]
  rw [Finset.prod_boole]
  congr 1
  simp [funext_iff]

lemma fr_one (A : Pauli n) (hA : A ≠ 0) : fr (pm A) 1 = 0 := by
  rw [← pm_zero, fr_pauli, if_neg hA]

lemma fr_one_one : fr (1 : MOp n) 1 = (2 : ℂ) ^ n := by
  rw [← pm_zero, fr_pauli, if_pos rfl]

lemma ip_lr (A B C D : MOp n) : ip (lr A B) (lr C D) = fr A C * fr B D := by
  have hR : fr A C * fr B D = ∑ a, ∑ b, ∑ c, ∑ d, star (A a b) * C a b * (star (B c d) * D c d) := by
    unfold fr
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
  rw [hR]
  unfold ip lr leftRight
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r2 _
  apply Finset.sum_congr rfl
  intro i2 _
  rw [star_mul']
  ring

lemma ip_add (g h₁ h₂ : SOp n) : ip g (h₁ + h₂) = ip g h₁ + ip g h₂ := by
  unfold ip
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma ip_sub (g h₁ h₂ : SOp n) : ip g (h₁ - h₂) = ip g h₁ - ip g h₂ := by
  unfold ip
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma ip_smul (g h : SOp n) (c : ℂ) : ip g (c • h) = c * ip g h := by
  unfold ip
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma ip_sum {ι : Type} (g : SOp n) (s : Finset ι) (f : ι → SOp n) :
    ip g (∑ i ∈ s, f i) = ∑ i ∈ s, ip g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add, ih]

lemma ip_ham (A B : Pauli n) (hA : A ≠ 0) (hB : B ≠ 0) (H : MOp n) :
    ip (lr (pm A) (pm B)) (hamSuper H) = 0 := by
  unfold hamSuper
  rw [ip_smul, ip_sub, ip_lr, ip_lr, fr_one B hB, fr_one A hA]
  ring

lemma ip_diss (A B P Q : Pauli n) (hA : A ≠ 0) (hB : B ≠ 0) :
    ip (lr (pm A) (pm B)) (dissBasis P Q) = fr (pm A) (pm P) * fr (pm B) (pm Q) := by
  unfold dissBasis
  rw [ip_sub, ip_smul, ip_add, ip_lr, ip_lr, ip_lr, fr_one B hB, fr_one A hA]
  ring

lemma ip_ham1 (A P : Pauli n) (hA : A ≠ 0) :
    ip (lr (pm A) 1) (hamSuper (pm P)) = -Complex.I * (fr (pm A) (pm P) * (2 : ℂ) ^ n) := by
  unfold hamSuper
  rw [ip_smul, ip_sub, ip_lr, ip_lr, fr_one A hA, fr_one_one]
  ring

lemma genHG_sub (x x' : CoeffArray n) :
    genHG x - genHG x' =
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0), (x.1 P - x'.1 P) • hamSuper (pm P) +
        ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
          ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), (x.2 P Q - x'.2 P Q) • dissBasis P Q := by
  unfold genHG
  rw [hamSuper_sum, hamSuper_sum]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel


lemma ip_genHG (x : CoeffArray n) (A B : Pauli n) (hA : A ≠ 0) (hB : B ≠ 0) :
    ip (lr (pm A) (pm B)) (genHG x) = (2 : ℂ) ^ n * (2 : ℂ) ^ n * x.2 A B := by
  unfold genHG
  rw [ip_add, ip_ham A B hA hB, zero_add, ip_sum]
  simp only [ip_sum, ip_smul, ip_diss A B _ _ hA hB, fr_pauli, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, if_pos hA, if_pos hB]
  ring

theorem uniqueness (x x' : CoeffArray n) (h : genHG x = genHG x') :
    (∀ P : Pauli n, P ≠ 0 → x.1 P = x'.1 P) ∧
      ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q = x'.2 P Q := by
  have hc : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hG : ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q = x'.2 P Q := by
    intro P Q hP hQ
    have := congrArg (ip (lr (pm P) (pm Q))) h
    rw [ip_genHG x P Q hP hQ, ip_genHG x' P Q hP hQ] at this
    have hcc : (2 : ℂ) ^ n * (2 : ℂ) ^ n ≠ 0 := mul_ne_zero hc hc
    exact mul_left_cancel₀ hcc this
  refine ⟨?_, hG⟩
  intro A hA
  have h0 : genHG x - genHG x' = 0 := sub_eq_zero.mpr h
  rw [genHG_sub] at h0
  have hdiss : ∑ P ∈ Finset.univ.filter (fun P : Pauli n => P ≠ 0),
      ∑ Q ∈ Finset.univ.filter (fun Q : Pauli n => Q ≠ 0), (x.2 P Q - x'.2 P Q) • dissBasis P Q = 0 := by
    apply Finset.sum_eq_zero
    intro P hP
    apply Finset.sum_eq_zero
    intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
    rw [hG P Q hP hQ, sub_self, zero_smul]
  rw [hdiss, add_zero] at h0
  have := congrArg (ip (lr (pm A) 1)) h0
  rw [ip_sum] at this
  simp only [ip_smul, ip_ham1 A _ hA, fr_pauli, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, if_pos hA] at this
  have hz : ip (lr (pm A) 1) (0 : SOp n) = 0 := by simp [ip]
  rw [hz] at this
  have hne : -Complex.I * ((2 : ℂ) ^ n * (2 : ℂ) ^ n) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (mul_ne_zero hc hc)
  have h3 : (x.1 A - x'.1 A) * (-Complex.I * ((2 : ℂ) ^ n * (2 : ℂ) ^ n)) = 0 := by
    linear_combination this
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact sub_eq_zero.mp h4
  · exact absurd h4 hne

/-! ### Locality and counting -/

theorem locality (k : ℕ) (D : Decomp n) (P Q : Pauli n) (h : k < (suppPair P Q).card) :
    kossak k D P Q = 0 := by
  unfold kossak
  apply Finset.sum_eq_zero
  intro e he
  rw [if_neg]
  rintro ⟨hP, hQ⟩
  simp only [regions, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [paulisOnNI, paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
  have hsub : suppPair P Q ⊆ e := Finset.union_subset hP.1 hQ.1
  have := Finset.card_le_card hsub
  omega

lemma support_nonempty' (P : Pauli n) (hP : P ≠ 0) : (support P).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hP
  funext i
  by_contra hi
  have hi' : P i ≠ 0 := by simpa using hi
  have : i ∈ support P := by simp [support, hi']
  rw [h] at this
  simp at this

/-- The admissible supports. -/
def supps (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ k)

lemma card_supps (n k : ℕ) : ((supps n k).card : ℝ) ≤ k * (n : ℝ) ^ k := by
  have hsub : supps n k ⊆ (Finset.Icc 1 k).biUnion
      (fun w => Finset.powersetCard w (Finset.univ : Finset (Fin n))) := by
    intro S hS
    simp only [supps, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨S.card, ⟨Finset.card_pos.mpr hS.1, hS.2⟩, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.Icc 1 k)
    (t := fun w => Finset.powersetCard w (Finset.univ : Finset (Fin n)))
  have h3 : ∑ w ∈ Finset.Icc 1 k, (Finset.powersetCard w (Finset.univ : Finset (Fin n))).card ≤
      ∑ _w ∈ Finset.Icc 1 k, n ^ k := by
    apply Finset.sum_le_sum
    intro w hw
    simp only [Finset.mem_Icc] at hw
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine (Nat.choose_le_pow n w).trans ?_
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [zero_pow (by omega), zero_pow (by omega)]
    · exact Nat.pow_le_pow_right hn hw.2
  have h4 : ((supps n k).card : ℕ) ≤ k * n ^ k := by
    have := h1.trans (h2.trans h3)
    simpa using this
  exact_mod_cast h4

lemma card_ham_le (k : ℕ) (D : Decomp n) :
    (Finset.univ.filter (fun P : Pauli n => P ≠ 0 ∧ hamCoeffs k D P ≠ 0)).card ≤
      (supps n k).card * 4 ^ k := by
  have hsub : Finset.univ.filter (fun P : Pauli n => P ≠ 0 ∧ hamCoeffs k D P ≠ 0) ⊆
      (supps n k).biUnion (fun S => Finset.univ.filter (fun P : Pauli n => support P ⊆ S)) := by
    intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨hP0, hPh⟩ := hP
    have : ∃ e ∈ regions n k, P ∈ paulisOnNI e := by
      by_contra hc
      push Not at hc
      apply hPh
      unfold hamCoeffs
      apply Finset.sum_eq_zero
      intro e he
      rw [if_neg (hc e he)]
    obtain ⟨e, he, hPe⟩ := this
    simp only [regions, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [paulisOnNI, paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hPe
    simp only [Finset.mem_biUnion, supps, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨support P, ⟨support_nonempty' P hP0, (Finset.card_le_card hPe.1).trans he⟩, le_rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro S hS
  simp only [supps, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hinj := Finset.card_le_card_of_injOn (fun P : Pauli n => fun i : S => P i)
    (s := Finset.univ.filter (fun P : Pauli n => support P ⊆ S))
    (t := (Finset.univ : Finset (S → Fin 4))) (fun _ _ => by simp) ?_
  · refine hinj.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) hS.2
  · intro P hP P' hP' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hP'
    funext i
    by_cases hi : i ∈ S
    · exact congrFun heq ⟨i, hi⟩
    · have h1 : P i = 0 := by
        by_contra hc; exact hi (hP (by simp [support, hc]))
      have h2 : P' i = 0 := by
        by_contra hc; exact hi (hP' (by simp [support, hc]))
      rw [h1, h2]

lemma card_kossak_le (k : ℕ) (D : Decomp n) :
    (Finset.univ.filter (fun v : Pauli n × Pauli n =>
      v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ kossak k D v.1 v.2 ≠ 0)).card ≤ (supps n k).card * 16 ^ k := by
  have hsub : Finset.univ.filter (fun v : Pauli n × Pauli n =>
      v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ kossak k D v.1 v.2 ≠ 0) ⊆
      (supps n k).biUnion (fun S => Finset.univ.filter
        (fun v : Pauli n × Pauli n => suppPair v.1 v.2 ⊆ S)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨h1, _, h3⟩ := hv
    have hk : (suppPair v.1 v.2).card ≤ k := by
      by_contra hc
      exact h3 (locality k D v.1 v.2 (by omega))
    simp only [Finset.mem_biUnion, supps, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨suppPair v.1 v.2, ⟨?_, hk⟩, le_rfl⟩
    obtain ⟨i, hi⟩ := support_nonempty' v.1 h1
    exact ⟨i, Finset.mem_union_left _ hi⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro S hS
  simp only [supps, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hinj := Finset.card_le_card_of_injOn
    (fun v : Pauli n × Pauli n => fun i : S => (v.1 i, v.2 i))
    (s := Finset.univ.filter (fun v : Pauli n × Pauli n => suppPair v.1 v.2 ⊆ S))
    (t := (Finset.univ : Finset (S → Fin 4 × Fin 4))) (fun _ _ => by simp) ?_
  · refine hinj.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    rw [show (4 * 4 : ℕ) = 16 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) hS.2
  · intro v hv v' hv' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hv'
    have hsupp : ∀ (w : Pauli n × Pauli n), suppPair w.1 w.2 ⊆ S → ∀ i, i ∉ S → w.1 i = 0 ∧ w.2 i = 0 := by
      intro w hw i hi
      constructor
      · by_contra hc; exact hi (hw (Finset.mem_union_left _ (by simp [support, hc])))
      · by_contra hc; exact hi (hw (Finset.mem_union_right _ (by simp [support, hc])))
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ S
      · exact congrArg Prod.fst (congrFun heq ⟨i, hi⟩)
      · rw [(hsupp v hv i hi).1, (hsupp v' hv' i hi).1]
    · funext i
      by_cases hi : i ∈ S
      · exact congrArg Prod.snd (congrFun heq ⟨i, hi⟩)
      · rw [(hsupp v hv i hi).2, (hsupp v' hv' i hi).2]




/-! ### Basic facts on `app`, `adjHS`, `hsNorm`, `chi` -/

lemma app_lr (A B X : MOp n) : app (lr A B) X = A * X * B := by
  ext i j
  simp only [app, applySuper, lr, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  ring

lemma app_add (g h : SOp n) (X : MOp n) : app (g + h) X = app g X + app h X := by
  ext i j; simp only [app, applySuper, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma app_sub (g h : SOp n) (X : MOp n) : app (g - h) X = app g X - app h X := by
  ext i j; simp only [app, applySuper, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma app_smul (c : ℂ) (g : SOp n) (X : MOp n) : app (c • g) X = c • app g X := by
  ext i j; simp only [app, applySuper, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma adj_lr (A B : MOp n) : adjHS (lr A B) = lr Aᴴ Bᴴ := by
  ext ij rs
  simp only [adjHS, lr, leftRight, Matrix.conjTranspose_apply, star_mul']
  try ring

lemma adj_add (g h : SOp n) : adjHS (g + h) = adjHS g + adjHS h := by
  simp only [adjHS, Matrix.conjTranspose_add]

lemma adj_sub (g h : SOp n) : adjHS (g - h) = adjHS g - adjHS h := by
  simp only [adjHS, Matrix.conjTranspose_sub]

lemma adj_smul (c : ℂ) (g : SOp n) : adjHS (c • g) = star c • adjHS g := by
  simp only [adjHS, Matrix.conjTranspose_smul]

lemma hsNorm_sq (X : MOp n) : hsNorm X ^ 2 = ∑ i, ∑ j, Complex.normSq (X i j) := by
  unfold hsNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => Complex.normSq_nonneg (X i j))))]

lemma hsNorm_nonneg (X : MOp n) : 0 ≤ hsNorm X := Real.sqrt_nonneg _

lemma sumsq_eq_trace (X : MOp n) : ((∑ i, ∑ j, Complex.normSq (X i j) : ℝ) : ℂ) = (Xᴴ * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma hsNorm_eq_of_trace (X Y : MOp n) (h : (Xᴴ * X).trace = (Yᴴ * Y).trace) : hsNorm X = hsNorm Y := by
  have h1 := sumsq_eq_trace X
  have h2 := sumsq_eq_trace Y
  have : (∑ i, ∑ j, Complex.normSq (X i j) : ℝ) = ∑ i, ∑ j, Complex.normSq (Y i j) := by
    exact_mod_cast (h1.trans (h.trans h2.symm))
  unfold hsNorm
  rw [this]

lemma hsNorm_mul_unitary_left (U X : MOp n) (hU : star U * U = 1) : hsNorm (U * X) = hsNorm X := by
  apply hsNorm_eq_of_trace
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, show Uᴴ = star U from rfl, hU,
    Matrix.one_mul]

lemma hsNorm_mul_unitary_right (X U : MOp n) (hU : U * star U = 1) : hsNorm (X * U) = hsNorm X := by
  apply hsNorm_eq_of_trace
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc X U Uᴴ, show U * Uᴴ = U * star U from rfl, hU, Matrix.mul_one]

lemma hsNorm_add_le (X Y : MOp n) : hsNorm (X + Y) ≤ hsNorm X + hsNorm Y := by
  have key : ∀ Z : MOp n, hsNorm Z = ‖(WithLp.toLp 2 (fun p : Qubits n × Qubits n => Z p.1 p.2) :
      EuclideanSpace ℂ (Qubits n × Qubits n))‖ := by
    intro Z
    rw [EuclideanSpace.norm_eq]
    unfold hsNorm
    congr 1
    rw [Fintype.sum_prod_type]
    simp [Complex.sq_norm]
  have hadd : (WithLp.toLp 2 (fun p : Qubits n × Qubits n => (X + Y) p.1 p.2) :
      EuclideanSpace ℂ (Qubits n × Qubits n)) =
      (WithLp.toLp 2 (fun p : Qubits n × Qubits n => X p.1 p.2) : EuclideanSpace ℂ (Qubits n × Qubits n)) +
      (WithLp.toLp 2 (fun p : Qubits n × Qubits n => Y p.1 p.2) : EuclideanSpace ℂ (Qubits n × Qubits n)) := by
    rw [← WithLp.toLp_add]; rfl
  rw [key, key X, key Y, hadd]
  exact norm_add_le _ _

lemma hsNorm_smul (c : ℂ) (X : MOp n) : hsNorm (c • X) = ‖c‖ * hsNorm X := by
  unfold hsNorm
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
  rw [Real.sqrt_mul (Complex.normSq_nonneg c), Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg c)]

lemma hsNorm_sub_le (X Y : MOp n) : hsNorm (X - Y) ≤ hsNorm X + hsNorm Y := by
  rw [sub_eq_add_neg]
  refine (hsNorm_add_le X (-Y)).trans ?_
  rw [show -Y = (-1 : ℂ) • Y by simp, hsNorm_smul]
  simp

lemma onePauli_unitary (a : Fin 4) (x y : Bool) :
    ∑ b, star (onePauli a b x) * onePauli a b y = if x = y then 1 else 0 := by
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Fintype.sum_bool]

lemma pm_star_mul (P : Pauli n) : star (pm P) * pm P = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, pm, pauliMatrix]
  have h : (∑ z : Qubits n, star (∏ i, onePauli (P i) (z i) (x i)) * ∏ i, onePauli (P i) (z i) (y i)) =
      ∏ i, ∑ b, star (onePauli (P i) b (x i)) * onePauli (P i) b (y i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro z _
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [h]
  simp only [onePauli_unitary]
  rw [Finset.prod_boole]
  congr 1
  simp [funext_iff]

lemma pm_unit (P : Pauli n) : star (pm P) * pm P = 1 ∧ pm P * star (pm P) = 1 := by
  have h := pm_star_mul P
  have hs : star (pm P) = pm P := pm_herm P
  rw [hs] at h ⊢
  exact ⟨h, h⟩

/-! ### The induced norm `‖·‖_{2→2}` -/

lemma entry_le_hsNorm (X : MOp n) (r s : Qubits n) : ‖X r s‖ ≤ hsNorm X := by
  unfold hsNorm
  rw [← Real.sqrt_sq (norm_nonneg (X r s))]
  apply Real.sqrt_le_sqrt
  rw [← Complex.normSq_eq_norm_sq]
  have h1 : Complex.normSq (X r s) ≤ ∑ j, Complex.normSq (X r j) :=
    Finset.single_le_sum (f := fun j => Complex.normSq (X r j)) (fun j _ => Complex.normSq_nonneg _)
      (Finset.mem_univ s)
  have h2 : ∑ j, Complex.normSq (X r j) ≤ ∑ i, ∑ j, Complex.normSq (X i j) :=
    Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (X i j))
      (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)) (Finset.mem_univ r)
  linarith

lemma hsNorm_le_l1 (Y : MOp n) : hsNorm Y ≤ ∑ i, ∑ j, ‖Y i j‖ := by
  have hnn : 0 ≤ ∑ i, ∑ j, ‖Y i j‖ := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
  rw [← Real.sqrt_sq hnn]
  unfold hsNorm
  apply Real.sqrt_le_sqrt
  have e : ∀ i j, Complex.normSq (Y i j) = ‖Y i j‖ ^ 2 := fun i j => Complex.normSq_eq_norm_sq _
  simp only [e]
  rw [← Finset.sum_product' (f := fun i j => ‖Y i j‖ ^ 2), ← Finset.sum_product' (f := fun i j => ‖Y i j‖)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun p _ => norm_nonneg _)

lemma app_bound (K : SOp n) (X : MOp n) :
    hsNorm (app K X) ≤ (∑ ij, ∑ rs, ‖K ij rs‖) * hsNorm X := by
  refine (hsNorm_le_l1 _).trans ?_
  have h : ∀ i j, ‖app K X i j‖ ≤ (∑ rs, ‖K (i, j) rs‖) * hsNorm X := by
    intro i j
    simp only [app, applySuper]
    calc ‖∑ r, ∑ s, K (i, j) (r, s) * X r s‖ ≤ ∑ r, ∑ s, ‖K (i, j) (r, s) * X r s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => norm_sum_le _ _))
      _ ≤ ∑ r, ∑ s, ‖K (i, j) (r, s)‖ * hsNorm X := by
          apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro s _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (entry_le_hsNorm X r s) (norm_nonneg _)
      _ = (∑ rs, ‖K (i, j) rs‖) * hsNorm X := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_mul]
  calc ∑ i, ∑ j, ‖app K X i j‖ ≤ ∑ i, ∑ j, (∑ rs, ‖K (i, j) rs‖) * hsNorm X :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
    _ = (∑ ij, ∑ rs, ‖K ij rs‖) * hsNorm X := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]

lemma norm22_bdd (K : SOp n) :
    BddAbove {r : ℝ | ∃ X : MOp n, X ≠ 0 ∧ r = hsNorm (app K X) / hsNorm X} := by
  refine ⟨∑ ij, ∑ rs, ‖K ij rs‖, ?_⟩
  rintro r ⟨X, _, rfl⟩
  have hC : 0 ≤ ∑ ij, ∑ rs, ‖K ij rs‖ := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  rcases (hsNorm_nonneg X).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact hC
  · rw [div_le_iff₀ hpos]; exact app_bound K X

lemma le_norm22 (K : SOp n) (X : MOp n) : hsNorm (app K X) ≤ norm22 K * hsNorm X := by
  by_cases hX : X = 0
  · subst hX
    have : app K 0 = 0 := by ext i j; simp [app, applySuper]
    rw [this]
    have h0 : hsNorm (0 : MOp n) = 0 := by simp [hsNorm]
    rw [h0, mul_zero]
  · have hpos : 0 < hsNorm X := by
      rcases (hsNorm_nonneg X).eq_or_lt with h0 | h
      · exfalso
        apply hX
        ext i j
        have := entry_le_hsNorm X i j
        rw [← h0] at this
        simpa using norm_le_zero_iff.mp this
      · exact h
    have hmem : hsNorm (app K X) / hsNorm X ∈
        {r : ℝ | ∃ X : MOp n, X ≠ 0 ∧ r = hsNorm (app K X) / hsNorm X} := ⟨X, hX, rfl⟩
    have := le_csSup (norm22_bdd K) hmem
    unfold norm22
    rwa [div_le_iff₀ hpos] at this

lemma norm22_le (K : SOp n) (B : ℝ) (hB : 0 ≤ B) (h : ∀ X : MOp n, hsNorm (app K X) ≤ B * hsNorm X) :
    norm22 K ≤ B := by
  unfold norm22
  apply csSup_le
  · exact ⟨_, 1, one_ne_zero, rfl⟩
  · rintro r ⟨X, _, rfl⟩
    rcases (hsNorm_nonneg X).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact hB
    · rw [div_le_iff₀ hpos]; exact h X

/-! ### Part (i): the elementary maps -/

lemma one_star : star (1 : MOp n) = 1 := star_one _

lemma adj_ham (H : MOp n) : adjHS (hamSuper H) = Complex.I • (lr Hᴴ 1 - lr 1 Hᴴ) := by
  unfold hamSuper
  rw [adj_smul, adj_sub, adj_lr, adj_lr, Matrix.conjTranspose_one]
  congr 1
  simp

lemma adj_diss (P Q : Pauli n) :
    adjHS (dissBasis P Q) = lr (pm P) (pm Q) - (1 / 2 : ℂ) • (lr (pm P * pm Q) 1 + lr 1 (pm P * pm Q)) := by
  unfold dissBasis
  rw [adj_sub, adj_smul, adj_add, adj_lr, adj_lr, adj_lr, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, pm_herm, pm_herm]
  congr 2
  simp

lemma ham_app_one (c : ℂ) (P : Pauli n) : app (adjHS (hamSuper (c • pm P))) 1 = 0 := by
  rw [adj_ham, app_smul, app_sub, app_lr, app_lr]
  simp

lemma diss_app_one (c : ℂ) (P Q : Pauli n) : app (adjHS (c • dissBasis P Q)) 1 = 0 := by
  rw [adj_smul, adj_diss, app_smul, app_sub, app_smul, app_add, app_lr, app_lr, app_lr]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [show pm P * pm Q + pm P * pm Q = (2 : ℂ) • (pm P * pm Q) by rw [two_smul]]
  rw [smul_smul]
  norm_num

lemma ham_norm (c : ℂ) (P : Pauli n) : norm22 (adjHS (hamSuper (c • pm P))) ≤ 2 * ‖c‖ := by
  apply norm22_le _ _ (by positivity)
  intro X
  rw [adj_ham, app_smul, app_sub, app_lr, app_lr, hsNorm_smul, Matrix.conjTranspose_smul, pm_herm]
  have hU := pm_unit P
  have h1 : hsNorm ((star c • pm P) * X * 1) = ‖c‖ * hsNorm X := by
    rw [Matrix.mul_one, Matrix.smul_mul, hsNorm_smul, hsNorm_mul_unitary_left _ _ hU.1, norm_star]
  have h2 : hsNorm (1 * X * (star c • pm P)) = ‖c‖ * hsNorm X := by
    rw [Matrix.one_mul, Matrix.mul_smul, hsNorm_smul, hsNorm_mul_unitary_right _ _ hU.2, norm_star]
  have h3 := hsNorm_sub_le ((star c • pm P) * X * 1) (1 * X * (star c • pm P))
  rw [h1, h2] at h3
  rw [Complex.norm_I, one_mul]
  linarith

lemma diss_norm (c : ℂ) (P Q : Pauli n) : norm22 (adjHS (c • dissBasis P Q)) ≤ 2 * ‖c‖ := by
  apply norm22_le _ _ (by positivity)
  intro X
  rw [adj_smul, adj_diss, app_smul, app_sub, app_smul, app_add, app_lr, app_lr, app_lr, hsNorm_smul,
    norm_star]
  have hP := pm_unit P
  have hQ := pm_unit Q
  have hPQ1 : star (pm P * pm Q) * (pm P * pm Q) = 1 := by
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (pm P)), hP.1, Matrix.one_mul, hQ.1]
  have hPQ2 : (pm P * pm Q) * star (pm P * pm Q) = 1 := by
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pm Q), hQ.2, Matrix.one_mul, hP.2]
  have h1 : hsNorm (pm P * X * pm Q) = hsNorm X := by
    rw [hsNorm_mul_unitary_right _ _ hQ.2, hsNorm_mul_unitary_left _ _ hP.1]
  have h2 : hsNorm (pm P * pm Q * X * 1) = hsNorm X := by
    rw [Matrix.mul_one, hsNorm_mul_unitary_left _ _ hPQ1]
  have h3 : hsNorm (1 * X * (pm P * pm Q)) = hsNorm X := by
    rw [Matrix.one_mul, hsNorm_mul_unitary_right _ _ hPQ2]
  have h4 := hsNorm_sub_le (pm P * X * pm Q)
    ((1 / 2 : ℂ) • (pm P * pm Q * X * 1 + 1 * X * (pm P * pm Q)))
  rw [hsNorm_smul] at h4
  have h5 := hsNorm_add_le (pm P * pm Q * X * 1) (1 * X * (pm P * pm Q))
  rw [h2, h3] at h5
  rw [h1] at h4
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hh] at h4
  have := hsNorm_nonneg X
  have hc := norm_nonneg c
  nlinarith

/-! ### Supports through χ-coefficients -/

lemma card_qubits : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := by
  simp [Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma chi_eq (L : SOp n) (A B : Pauli n) :
    chi L A B = ip (lr (pm A) (pm B)) L / ((2 : ℂ) ^ n) ^ 2 := by
  unfold chi frobeniusInner ip
  rw [card_qubits]

lemma support_zero : support (0 : Pauli n) = ∅ := by
  ext i; simp [support]

lemma onePauli_trace (a : Fin 4) (ha : a ≠ 0) :
    ∑ x : Bool, ∑ y : Bool, star (onePauli a x y) * (∑ c : Bool, onePauli 0 x c * onePauli 0 c y) = 0 := by
  fin_cases a <;> simp_all [onePauli, Fintype.sum_bool]

lemma fr_prod_supp (A P Q : Pauli n) (h : fr (pm A) (pm Q * pm P) ≠ 0) :
    support A ⊆ support P ∪ support Q := by
  intro i hi
  by_contra hc
  apply h
  simp only [support, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_not] at hi hc
  have hprod : ∀ x y : Qubits n, (pm Q * pm P) x y =
      ∏ t, ∑ c : Bool, onePauli (Q t) (x t) c * onePauli (P t) c (y t) := by
    intro x y
    simp only [Matrix.mul_apply, pm, pauliMatrix]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.prod_mul_distrib]
  unfold fr
  simp only [hprod, pm, pauliMatrix, star_prod, ← Finset.prod_mul_distrib]
  have h2 : (∑ x : Qubits n, ∑ y : Qubits n, ∏ t, star (onePauli (A t) (x t) (y t)) *
      ∑ c : Bool, onePauli (Q t) (x t) c * onePauli (P t) c (y t)) =
      ∏ t, ∑ a : Bool, ∑ b : Bool, star (onePauli (A t) a b) *
        ∑ c : Bool, onePauli (Q t) a c * onePauli (P t) c b := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h2]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hc.1, hc.2]
  exact onePauli_trace (A i) hi

lemma ip_ham_gen (A B P : Pauli n) :
    ip (lr (pm A) (pm B)) (hamSuper (pm P)) =
      -Complex.I * (fr (pm A) (pm P) * fr (pm B) 1 - fr (pm A) 1 * fr (pm B) (pm P)) := by
  unfold hamSuper
  rw [ip_smul, ip_sub, ip_lr, ip_lr]

lemma ip_diss_gen (A B P Q : Pauli n) :
    ip (lr (pm A) (pm B)) (dissBasis P Q) =
      fr (pm A) (pm P) * fr (pm B) (pm Q) -
        (1 / 2 : ℂ) * (fr (pm A) (pm Q * pm P) * fr (pm B) 1 + fr (pm A) 1 * fr (pm B) (pm Q * pm P)) := by
  unfold dissBasis
  rw [ip_sub, ip_smul, ip_add, ip_lr, ip_lr, ip_lr]

lemma fr_one_gen (A : Pauli n) : fr (pm A) 1 = if A = 0 then (2 : ℂ) ^ n else 0 := by
  rw [← pm_zero, fr_pauli]

lemma supOp_ham (c : ℂ) (P : Pauli n) : SupOpOn (support P) (hamSuper (c • pm P)) := by
  intro A B hchi
  rw [chi_eq, hamSuper_smul, ip_smul, ip_ham_gen, fr_one_gen, fr_one_gen, fr_pauli, fr_pauli] at hchi
  unfold suppPair
  by_cases hAP : A = P
  · by_cases hB : B = 0
    · subst hAP; subst hB; rw [support_zero, Finset.union_empty]
    · by_cases hA0 : A = 0
      · subst hA0
        by_cases hBP : B = P
        · subst hBP; simp [support_zero]
        · exfalso; apply hchi; simp [hB, hBP]
      · exfalso; apply hchi; simp [hB, hA0]
  · by_cases hA0 : A = 0
    · by_cases hBP : B = P
      · subst hA0; subst hBP; rw [support_zero, Finset.empty_union]
      · exfalso; apply hchi; simp [hAP, hBP]
    · exfalso; apply hchi; simp [hAP, hA0]

lemma supOp_diss (c : ℂ) (P Q : Pauli n) : SupOpOn (suppPair P Q) (c • dissBasis P Q) := by
  intro A B hchi
  rw [chi_eq, ip_smul, ip_diss_gen, fr_one_gen, fr_one_gen, fr_pauli, fr_pauli] at hchi
  unfold suppPair
  by_cases hAB : A = P ∧ B = Q
  · obtain ⟨rfl, rfl⟩ := hAB; exact le_rfl
  · have h1 : (if A = P then (2 : ℂ) ^ n else 0) * (if B = Q then (2 : ℂ) ^ n else 0) = 0 := by
      by_cases hA : A = P
      · rw [if_neg (fun h => hAB ⟨hA, h⟩), mul_zero]
      · rw [if_neg hA, zero_mul]
    rw [h1, zero_sub] at hchi
    by_cases hB0 : B = 0
    · subst hB0
      rw [support_zero, Finset.union_empty]
      apply fr_prod_supp A P Q
      intro hfr
      apply hchi
      rw [hfr]
      by_cases hA0 : A = 0
      · subst hA0
        have : fr (pm (0 : Pauli n)) (pm Q * pm P) = 0 := hfr ▸ rfl
        simp [hfr]
      · simp [hA0]
    · by_cases hA0 : A = 0
      · subst hA0
        rw [support_zero, Finset.empty_union]
        apply fr_prod_supp B P Q
        intro hfr
        apply hchi
        simp [hfr, hB0]
      · exfalso; apply hchi; simp [hA0, hB0]

/-! ### Part (ii): χ-coefficients of a term are bounded by `‖L†‖_{2→2}` -/

lemma chi_add (K₁ K₂ : SOp n) (A B : Pauli n) : chi (K₁ + K₂) A B = chi K₁ A B + chi K₂ A B := by
  rw [chi_eq, chi_eq, chi_eq, ip_add, add_div]

lemma chi_smul (c : ℂ) (K : SOp n) (A B : Pauli n) : chi (c • K) A B = c * chi K A B := by
  rw [chi_eq, chi_eq, ip_smul, mul_div_assoc]

lemma chi_zero (A B : Pauli n) : chi (0 : SOp n) A B = 0 := by
  rw [chi_eq]; simp [ip]

lemma chi_sum {ι : Type} (s : Finset ι) (K : ι → SOp n) (A B : Pauli n) :
    chi (∑ i ∈ s, K i) A B = ∑ i ∈ s, chi (K i) A B := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, chi_add, ih]

lemma ip_eq_sum (L : SOp n) (A B : MOp n) :
    ip (lr A B) L = ∑ rs : Qubits n × Qubits n,
      star ((app (adjHS L) (A * Matrix.single rs.1 rs.2 (1 : ℂ) * B)) rs.1 rs.2) := by
  have hM : ∀ (r s : Qubits n) (i j : Qubits n),
      (A * Matrix.single r s (1 : ℂ) * B : MOp n) i j = A i r * B s j := by
    intro r s i j
    simp only [Matrix.mul_apply, Matrix.single_apply, ite_and]
    simp [Finset.sum_ite_eq, ite_mul]
  simp only [app, applySuper, adjHS, Matrix.conjTranspose_apply, hM, star_sum, star_mul', star_star]
  unfold ip lr leftRight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro rs _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i1 _
  apply Finset.sum_congr rfl; intro i2 _
  rw [star_mul']
  ring

lemma hsNorm_single (r s : Qubits n) : hsNorm (Matrix.single r s (1 : ℂ)) = 1 := by
  unfold hsNorm
  have h : (∑ i, ∑ j, Complex.normSq ((Matrix.single r s (1 : ℂ)) i j)) = 1 := by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [Matrix.single_apply]
      · intro j _ hj
        simp [Matrix.single_apply, Ne.symm hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [Matrix.single_apply, Ne.symm hi]
    · simp
  rw [h, Real.sqrt_one]

lemma chi_le (L : SOp n) (A B : Pauli n) : ‖chi L A B‖ ≤ norm22 (adjHS L) := by
  rw [chi_eq, norm_div, ip_eq_sum]
  have hA := pm_unit A
  have hB := pm_unit B
  have hterm : ∀ rs : Qubits n × Qubits n,
      ‖star ((app (adjHS L) (pm A * Matrix.single rs.1 rs.2 1 * pm B)) rs.1 rs.2)‖ ≤ norm22 (adjHS L) := by
    intro rs
    rw [norm_star]
    refine (entry_le_hsNorm _ rs.1 rs.2).trans ?_
    refine (le_norm22 _ _).trans (le_of_eq ?_)
    rw [hsNorm_mul_unitary_right _ _ hB.2, hsNorm_mul_unitary_left _ _ hA.1, hsNorm_single, mul_one]
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun rs (_ : rs ∈ Finset.univ) => hterm rs))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card (Qubits n × Qubits n) : ℝ) = ‖((2 : ℂ) ^ n) ^ 2‖ := by
    rw [Fintype.card_prod]
    simp [Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [hcard] at hsum
  have hpos : 0 < ‖((2 : ℂ) ^ n) ^ 2‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ (pow_ne_zero _ two_ne_zero))
  rw [div_le_iff₀ hpos]
  linarith

/-! ### Supports of the local terms -/

lemma supOp_add {S : Finset (Fin n)} {K₁ K₂ : SOp n} (h₁ : SupOpOn S K₁) (h₂ : SupOpOn S K₂) :
    SupOpOn S (K₁ + K₂) := by
  intro A B h
  rw [chi_add] at h
  by_cases hc : chi K₁ A B = 0
  · rw [hc, zero_add] at h; exact h₂ A B h
  · exact h₁ A B hc

lemma supOp_smul {S : Finset (Fin n)} (c : ℂ) {K : SOp n} (h : SupOpOn S K) : SupOpOn S (c • K) := by
  intro A B hc
  rw [chi_smul] at hc
  exact h A B (right_ne_zero_of_mul hc)

lemma supOp_sum {S : Finset (Fin n)} {ι : Type} (s : Finset ι) (K : ι → SOp n)
    (h : ∀ i ∈ s, SupOpOn S (K i)) : SupOpOn S (∑ i ∈ s, K i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro A B hc; rw [Finset.sum_empty, chi_zero] at hc; exact absurd rfl hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact supOp_add (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma supOp_mono {S T : Finset (Fin n)} (hST : S ⊆ T) {K : SOp n} (h : SupOpOn S K) : SupOpOn T K :=
  fun A B hc => (h A B hc).trans hST

lemma termSuper_form (e : Finset (Fin n)) (τ : TermData n) :
    termSuper e τ = ∑ P ∈ paulisOnNI e, ((τ.ham P : ℝ) : ℂ) • hamSuper (pm P) +
      ∑ P ∈ paulisOnNI e, ∑ Q ∈ paulisOnNI e,
        (∑ a : Fin τ.r, τ.jump a P * star (τ.jump a Q)) • dissBasis P Q := by
  unfold termSuper termHam
  rw [hamSuper_sum]
  congr 1
  have h2 : ∀ a : Fin τ.r, (lr (termJump e τ a) (termJump e τ a)ᴴ -
      (1 / 2 : ℂ) • (lr ((termJump e τ a)ᴴ * termJump e τ a) 1 + lr 1 ((termJump e τ a)ᴴ * termJump e τ a))) =
      ∑ P ∈ paulisOnNI e, ∑ Q ∈ paulisOnNI e, (τ.jump a P * star (τ.jump a Q)) • dissBasis P Q := by
    intro a
    unfold termJump
    exact diss_expand (paulisOnNI e) (τ.jump a)
  rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q _
  rw [Finset.sum_smul]

lemma supOp_term (e : Finset (Fin n)) (τ : TermData n) : SupOpOn e (termSuper e τ) := by
  rw [termSuper_form]
  apply supOp_add
  · apply supOp_sum
    intro P hP
    apply supOp_smul
    have h := supOp_ham 1 P
    rw [one_smul] at h
    simp only [paulisOnNI, paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    exact supOp_mono hP.1 h
  · apply supOp_sum
    intro P hP
    apply supOp_sum
    intro Q hQ
    have h := supOp_diss (∑ a : Fin τ.r, τ.jump a P * star (τ.jump a Q)) P Q
    simp only [paulisOnNI, paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
    exact supOp_mono (Finset.union_subset hP.1 hQ.1) h

/-! ### Counting indices inside a region -/

lemma card_hfilter (k : ℕ) (e : Finset (Fin n)) (he : e.card ≤ k) :
    ((hIdx n k).filter (fun P => support P ⊆ e)).card ≤ 4 ^ k - 1 := by
  have hinj := Finset.card_le_card_of_injOn (fun P : Pauli n => fun i : e => P i)
    (s := (hIdx n k).filter (fun P => support P ⊆ e))
    (t := (Finset.univ : Finset (e → Fin 4)).erase 0) ?_ ?_
  · refine hinj.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) he) 1
  · intro P hP
    simp only [Finset.coe_filter, hIdx, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    intro h0
    apply hP.1.1
    funext i
    by_cases hi : i ∈ e
    · exact congrFun h0 ⟨i, hi⟩
    · by_contra hc
      have hc' : P i ≠ 0 := by simpa using hc
      exact hi (hP.2 (by simp [support, hc']))
  · intro P hP P' hP' heq
    simp only [Finset.coe_filter, hIdx, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hP'
    funext i
    by_cases hi : i ∈ e
    · exact congrFun heq ⟨i, hi⟩
    · have h1 : P i = 0 := by by_contra hc; exact hi (hP.2 (by simp [support, hc]))
      have h2 : P' i = 0 := by by_contra hc; exact hi (hP'.2 (by simp [support, hc]))
      rw [h1, h2]

lemma card_Gfilter (k : ℕ) (e : Finset (Fin n)) (he : e.card ≤ k) :
    ((GIdx n k).filter (fun v => suppPair v.1 v.2 ⊆ e)).card ≤ (4 ^ k - 1) ^ 2 := by
  have hsub : (GIdx n k).filter (fun v => suppPair v.1 v.2 ⊆ e) ⊆
      ((hIdx n k).filter (fun P => support P ⊆ e)) ×ˢ ((hIdx n k).filter (fun P => support P ⊆ e)) := by
    intro v hv
    simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨⟨h1, h2, _⟩, h4⟩ := hv
    have hs1 : support v.1 ⊆ e := (Finset.subset_union_left).trans h4
    have hs2 : support v.2 ⊆ e := (Finset.subset_union_right).trans h4
    simp only [Finset.mem_product, hIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨⟨h1, (Finset.card_le_card hs1).trans he⟩, hs1⟩, ⟨⟨h2, (Finset.card_le_card hs2).trans he⟩, hs2⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (card_hfilter k e he) (card_hfilter k e he)

lemma coeff_bound_e (k : ℕ) (e : Finset (Fin n)) (he : e.card ≤ k) (L : SOp n) :
    ∑ P ∈ (hIdx n k).filter (fun P => support P ⊆ e), (‖chi L P 0‖ + ‖chi L 0 P‖) +
      ∑ v ∈ (GIdx n k).filter (fun v => suppPair v.1 v.2 ⊆ e), ‖chi L v.1 v.2‖ ≤
        ((16 : ℝ) ^ k - 1) * norm22 (adjHS L) := by
  set N := norm22 (adjHS L) with hN
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (chi_le L 0 0)
  have h1 : ∑ P ∈ (hIdx n k).filter (fun P => support P ⊆ e), (‖chi L P 0‖ + ‖chi L 0 P‖) ≤
      ((hIdx n k).filter (fun P => support P ⊆ e)).card * (2 * N) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro P _
    have := chi_le L P 0
    have := chi_le L 0 P
    linarith
  have h2 : ∑ v ∈ (GIdx n k).filter (fun v => suppPair v.1 v.2 ⊆ e), ‖chi L v.1 v.2‖ ≤
      ((GIdx n k).filter (fun v => suppPair v.1 v.2 ⊆ e)).card * N := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro v _
    exact chi_le L v.1 v.2
  have hc1 : (((hIdx n k).filter (fun P => support P ⊆ e)).card : ℝ) ≤ (4 : ℝ) ^ k - 1 := by
    have := card_hfilter k e he
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    calc (((hIdx n k).filter (fun P => support P ⊆ e)).card : ℝ) ≤ ((4 ^ k - 1 : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = (4 : ℝ) ^ k - 1 := by rw [Nat.cast_sub h4]; push_cast; ring
  have hc2 : (((GIdx n k).filter (fun v => suppPair v.1 v.2 ⊆ e)).card : ℝ) ≤ ((4 : ℝ) ^ k - 1) ^ 2 := by
    have := card_Gfilter k e he
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    calc (((GIdx n k).filter (fun v => suppPair v.1 v.2 ⊆ e)).card : ℝ) ≤ (((4 ^ k - 1) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = ((4 : ℝ) ^ k - 1) ^ 2 := by rw [Nat.cast_pow, Nat.cast_sub h4]; push_cast; ring
  have h16 : (16 : ℝ) ^ k = ((4 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4pos : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  calc _ ≤ ((hIdx n k).filter (fun P => support P ⊆ e)).card * (2 * N) +
        ((GIdx n k).filter (fun v => suppPair v.1 v.2 ⊆ e)).card * N := add_le_add h1 h2
    _ ≤ ((4 : ℝ) ^ k - 1) * (2 * N) + ((4 : ℝ) ^ k - 1) ^ 2 * N := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hc1 (by positivity)
        · exact mul_le_mul_of_nonneg_right hc2 hN0
    _ = ((16 : ℝ) ^ k - 1) * N := by rw [h16]; ring

/-! ### Part (ii) -/

lemma chi_genK_restrict (k : ℕ) (D : Decomp n) (j : Fin n) (A B : Pauli n) (hj : j ∈ suppPair A B) :
    chi (genK k D) A B = ∑ e ∈ (regions n k).filter (fun e => j ∈ e), chi (D.term e) A B := by
  unfold genK
  rw [chi_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with hje
  · rfl
  · by_contra hc
    exact hje (supOp_term e (D e) A B hc hj)

lemma term_zero_outside (e : Finset (Fin n)) (τ : TermData n) (A B : Pauli n)
    (h : ¬ suppPair A B ⊆ e) : chi (termSuper e τ) A B = 0 := by
  by_contra hc
  exact h (supOp_term e τ A B hc)

lemma site_bound (k : ℕ) (D : Decomp n) (j : Fin n) :
    (∑ P ∈ (hIdx n k).filter (fun P => j ∈ support P), ‖(dblH (coeffs (genK k D))).1 P‖) +
      ∑ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖(dblH (coeffs (genK k D))).2 v.1 v.2‖ ≤
        ((16 : ℝ) ^ k - 1) * ∑ e ∈ (regions n k).filter (fun e => j ∈ e), norm22 (adjHS (D.term e)) := by
  set Rj := (regions n k).filter (fun e => j ∈ e) with hRj
  have hsuppP : ∀ P : Pauli n, j ∈ support P → j ∈ suppPair P 0 ∧ j ∈ suppPair 0 P := by
    intro P hP
    exact ⟨Finset.mem_union_left _ hP, Finset.mem_union_right _ hP⟩
  -- the Hamiltonian part
  have hH : ∀ P ∈ (hIdx n k).filter (fun P => j ∈ support P),
      ‖(dblH (coeffs (genK k D))).1 P‖ ≤
        ∑ e ∈ Rj, (‖chi (D.term e) P 0‖ + ‖chi (D.term e) 0 P‖) := by
    intro P hP
    simp only [Finset.mem_filter] at hP
    obtain ⟨h1, h2⟩ := hsuppP P hP.2
    simp only [dblH, coeffs, extract]
    rw [chi_genK_restrict k D j P 0 h1, chi_genK_restrict k D j 0 P h2, ← Finset.sum_sub_distrib]
    rw [show (2 : ℂ) * (Complex.I / 2 * ∑ e ∈ Rj, (chi (D.term e) P 0 - chi (D.term e) 0 P)) =
      Complex.I * ∑ e ∈ Rj, (chi (D.term e) P 0 - chi (D.term e) 0 P) by ring]
    rw [norm_mul, Complex.norm_I, one_mul, Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun e _ => norm_sub_le _ _)
  have hG : ∀ v ∈ (GIdx n k).filter (fun v => j ∈ suppPair v.1 v.2),
      ‖(dblH (coeffs (genK k D))).2 v.1 v.2‖ ≤ ∑ e ∈ Rj, ‖chi (D.term e) v.1 v.2‖ := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    simp only [dblH, coeffs, extract]
    rw [chi_genK_restrict k D j v.1 v.2 hv.2]
    exact norm_sum_le _ _
  refine (add_le_add (Finset.sum_le_sum hH) (Finset.sum_le_sum hG)).trans ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := (GIdx n k).filter _), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  simp only [hRj, regions, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine le_trans ?_ (coeff_bound_e k e he.1 (D.term e))
  apply add_le_add
  · rw [← Finset.sum_filter_of_ne (p := fun P => support P ⊆ e)]
    · rw [Finset.filter_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro P hP
        simp only [Finset.mem_filter] at hP ⊢
        exact ⟨hP.1, hP.2.2⟩
      · intro P _ _
        positivity
    · intro P _ hne
      by_contra hsub
      apply hne
      have h1 : chi (D.term e) P 0 = 0 := term_zero_outside e (D e) P 0 (by
        unfold suppPair; rw [support_zero, Finset.union_empty]; exact hsub)
      have h2 : chi (D.term e) 0 P = 0 := term_zero_outside e (D e) 0 P (by
        unfold suppPair; rw [support_zero, Finset.empty_union]; exact hsub)
      rw [h1, h2]; simp
  · rw [← Finset.sum_filter_of_ne (p := fun v => suppPair v.1 v.2 ⊆ e)]
    · rw [Finset.filter_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.2⟩
      · intro v _ _
        positivity
    · intro v _ hne
      by_contra hsub
      apply hne
      have h' : chi (D.term e) v.1 v.2 = 0 := term_zero_outside e (D e) v.1 v.2 hsub
      rw [h']
      simp

theorem part2 (k : ℕ) (D : Decomp n) :
    locNorm k (dblH (coeffs (genK k D))) ≤ (16 ^ k - 1) * alphaD k D := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · unfold locNorm alphaD
    simp [Real.iSup_of_isEmpty]
  · unfold locNorm
    apply ciSup_le
    intro j
    refine (site_bound k D j).trans ?_
    have h16 : (0 : ℝ) ≤ (16 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ (16 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    apply mul_le_mul_of_nonneg_left _ h16
    unfold alphaD
    exact le_ciSup (f := fun u : Fin n => ∑ e ∈ (regions n k).filter (fun e => u ∈ e),
      norm22 (adjHS (D.term e))) (Finite.bddAbove_range _) j


/-! ### Pauli completeness -/

lemma onePauli_complete (i r i' r' : Bool) :
    ∑ a : Fin 4, onePauli a i r * star (onePauli a i' r') = if i = i' ∧ r = r' then 2 else 0 := by
  cases i <;> cases r <;> cases i' <;> cases r' <;> simp [onePauli, Fin.sum_univ_four] <;> norm_num

lemma pm_complete (i r i' r' : Qubits n) :
    ∑ A : Pauli n, pm A i r * star (pm A i' r') = if i = i' ∧ r = r' then (2 : ℂ) ^ n else 0 := by
  simp only [pm, pauliMatrix, star_prod, ← Finset.prod_mul_distrib]
  have h : (∑ A : Pauli n, ∏ t, onePauli (A t) (i t) (r t) * star (onePauli (A t) (i' t) (r' t))) =
      ∏ t, ∑ a : Fin 4, onePauli a (i t) (r t) * star (onePauli a (i' t) (r' t)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h]
  simp only [onePauli_complete]
  by_cases h : i = i' ∧ r = r'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ t, ¬ (i t = i' t ∧ r t = r' t) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext (fun t => (hc t).1), funext (fun t => (hc t).2)⟩
    obtain ⟨t, ht⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma coef_eq (X : MOp n) (A : Pauli n) : pauliCoefficient X A = fr (pm A) X / (2 : ℂ) ^ n := by
  unfold pauliCoefficient fr
  congr 1
  rw [Matrix.trace, Finset.sum_comm]
  simp only [Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro r _
  have : star (pm A r i) = pm A i r := by
    have h := congrFun (congrFun (pm_herm A) i) r
    simpa [Matrix.conjTranspose_apply] using h
  rw [this]

lemma op_expand (X : MOp n) : X = ∑ A : Pauli n, pauliCoefficient X A • pm A := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coef_eq, fr]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have step1 : ∀ A : Pauli n, (∑ i, ∑ r, star (pm A i r) * X i r) / (2 : ℂ) ^ n * pm A x y =
      ∑ i, ∑ r, X i r * (pm A x y * star (pm A i r)) / (2 : ℂ) ^ n := by
    intro A
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    ring
  rw [Finset.sum_congr rfl (fun A _ => step1 A)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  have step2 : ∀ i r : Qubits n, ∑ A : Pauli n, X i r * (pm A x y * star (pm A i r)) / (2 : ℂ) ^ n =
      X i r * (if x = i ∧ y = r then (2 : ℂ) ^ n else 0) / (2 : ℂ) ^ n := by
    intro i r
    rw [← Finset.sum_div, ← Finset.mul_sum, pm_complete]
  simp only [step2]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp [h2]
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro r _
    simp [Ne.symm hi]
  · simp

lemma sop_expand (K : SOp n) :
    K = ∑ A : Pauli n, ∑ B : Pauli n, chi K A B • lr (pm A) (pm B) := by
  ext ij rs
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, chi_eq, ip, lr, leftRight]
  have h2 : ((2 : ℂ) ^ n) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  have step1 : ∀ A B : Pauli n,
      (∑ p, ∑ q, star (pm A p.1 q.1 * pm B q.2 p.2) * K p q) / ((2 : ℂ) ^ n) ^ 2 *
        (pm A ij.1 rs.1 * pm B rs.2 ij.2) =
      ∑ p, ∑ q, K p q * ((pm A ij.1 rs.1 * star (pm A p.1 q.1)) *
        (pm B rs.2 ij.2 * star (pm B q.2 p.2))) / ((2 : ℂ) ^ n) ^ 2 := by
    intro A B
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro q _
    rw [star_mul']
    ring
  simp only [step1]
  -- bring `p, q` outside
  rw [Finset.sum_congr rfl (fun A _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun A _ => Finset.sum_comm))]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_comm)]
  have step2 : ∀ p q : Qubits n × Qubits n,
      ∑ A : Pauli n, ∑ B : Pauli n, K p q * ((pm A ij.1 rs.1 * star (pm A p.1 q.1)) *
        (pm B rs.2 ij.2 * star (pm B q.2 p.2))) / ((2 : ℂ) ^ n) ^ 2 =
      K p q * ((if ij.1 = p.1 ∧ rs.1 = q.1 then (2 : ℂ) ^ n else 0) *
        (if rs.2 = q.2 ∧ ij.2 = p.2 then (2 : ℂ) ^ n else 0)) / ((2 : ℂ) ^ n) ^ 2 := by
    intro p q
    rw [← pm_complete, ← pm_complete, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro A _
    rw [Finset.mul_sum, Finset.sum_div]
  simp only [step2]
  rw [Finset.sum_eq_single ij]
  · rw [Finset.sum_eq_single rs]
    · simp only [and_self, if_true]
      field_simp
    · intro q _ hq
      have : ¬ (rs.1 = q.1 ∧ rs.2 = q.2) := by
        intro h; apply hq; exact Prod.ext h.1.symm h.2.symm
      by_cases h1 : rs.1 = q.1
      · have h2' : ¬ rs.2 = q.2 := fun h => this ⟨h1, h⟩
        simp [h2']
      · simp [h1]
    · simp
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro q _
    have : ¬ (ij.1 = p.1 ∧ ij.2 = p.2) := by
      intro h; apply hp; exact Prod.ext h.1.symm h.2.symm
    by_cases h1 : ij.1 = p.1
    · have h2' : ¬ ij.2 = p.2 := fun h => this ⟨h1, h⟩
      simp [h2']
    · simp [h1]
  · simp

/-! ### Products of Pauli strings -/

lemma pm_mul_entry (A P : Pauli n) (x y : Qubits n) :
    (pm A * pm P) x y = ∏ t, ∑ c : Bool, onePauli (A t) (x t) c * onePauli (P t) c (y t) := by
  simp only [Matrix.mul_apply, pm, pauliMatrix]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.prod_mul_distrib]

lemma onePauli_comm0 (a : Fin 4) (x y : Bool) :
    ∑ c : Bool, onePauli 0 x c * onePauli a c y = ∑ c : Bool, onePauli a x c * onePauli 0 c y := by
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Fintype.sum_bool]

lemma pm_comm (A P : Pauli n) (h : ∀ t, A t = 0 ∨ P t = 0) : pm A * pm P = pm P * pm A := by
  ext x y
  rw [pm_mul_entry, pm_mul_entry]
  apply Finset.prod_congr rfl
  intro t _
  rcases h t with h1 | h1
  · rw [h1, onePauli_comm0]
  · rw [h1, onePauli_comm0]

lemma disj_of_supp (A P : Pauli n) (S : Finset (Fin n)) (hA : support A ⊆ S) (hP : Disjoint (support P) S) :
    ∀ t, A t = 0 ∨ P t = 0 := by
  intro t
  by_contra hc
  push Not at hc
  have h1 : t ∈ support A := by simp [support, hc.1]
  have h2 : t ∈ support P := by simp [support, hc.2]
  exact Finset.disjoint_left.mp hP h2 (hA h1)

lemma pm_mul3_entry (A P B : Pauli n) (x y : Qubits n) :
    (pm A * pm P * pm B) x y = ∏ t, ∑ d : Bool,
      (∑ c : Bool, onePauli (A t) (x t) c * onePauli (P t) c d) * onePauli (B t) d (y t) := by
  rw [Matrix.mul_apply]
  simp only [pm_mul_entry]
  simp only [pm, pauliMatrix]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.prod_mul_distrib]

lemma onePauli_trace3 (a : Fin 4) (ha : a ≠ 0) :
    ∑ x : Bool, ∑ y : Bool, star (onePauli a x y) *
      ∑ d : Bool, (∑ c : Bool, onePauli 0 x c * onePauli 0 c d) * onePauli 0 d y = 0 := by
  fin_cases a <;> simp_all [onePauli, Fintype.sum_bool]

lemma coef_mul3 (A P B R : Pauli n) (h : pauliCoefficient (pm A * pm P * pm B) R ≠ 0) :
    support R ⊆ support A ∪ support P ∪ support B := by
  intro i hi
  by_contra hc
  apply h
  rw [coef_eq]
  simp only [support, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_not] at hi hc
  rw [div_eq_zero_iff]
  left
  unfold fr
  simp only [pm_mul3_entry]
  simp only [pm, pauliMatrix, star_prod, ← Finset.prod_mul_distrib]
  have h2 : (∑ x : Qubits n, ∑ y : Qubits n, ∏ t, star (onePauli (R t) (x t) (y t)) *
      ∑ d : Bool, (∑ c : Bool, onePauli (A t) (x t) c * onePauli (P t) c d) * onePauli (B t) d (y t)) =
      ∏ t, ∑ a : Bool, ∑ b : Bool, star (onePauli (R t) a b) *
        ∑ d : Bool, (∑ c : Bool, onePauli (A t) a c * onePauli (P t) c d) * onePauli (B t) d b := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h2]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hc.1.1, hc.1.2, hc.2]
  exact onePauli_trace3 (R i) hi

/-! ### Supports of operators -/

lemma coef_add (X Y : MOp n) (R : Pauli n) :
    pauliCoefficient (X + Y) R = pauliCoefficient X R + pauliCoefficient Y R := by
  unfold pauliCoefficient
  rw [Matrix.mul_add, Matrix.trace_add, add_div]

lemma coef_smul (c : ℂ) (X : MOp n) (R : Pauli n) :
    pauliCoefficient (c • X) R = c * pauliCoefficient X R := by
  unfold pauliCoefficient
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

lemma coef_zero (R : Pauli n) : pauliCoefficient (0 : MOp n) R = 0 := by
  unfold pauliCoefficient; simp

lemma suppOn_add {S : Finset (Fin n)} {X Y : MOp n} (hX : SuppOn S X) (hY : SuppOn S Y) :
    SuppOn S (X + Y) := by
  intro R h
  rw [coef_add] at h
  by_cases hc : pauliCoefficient X R = 0
  · rw [hc, zero_add] at h; exact hY R h
  · exact hX R hc

lemma suppOn_smul {S : Finset (Fin n)} (c : ℂ) {X : MOp n} (hX : SuppOn S X) : SuppOn S (c • X) := by
  intro R h
  rw [coef_smul] at h
  exact hX R (right_ne_zero_of_mul h)

lemma suppOn_zero (S : Finset (Fin n)) : SuppOn S (0 : MOp n) := by
  intro R h; rw [coef_zero] at h; exact absurd rfl h

lemma suppOn_sum {S : Finset (Fin n)} {ι : Type} (s : Finset ι) (X : ι → MOp n)
    (h : ∀ i ∈ s, SuppOn S (X i)) : SuppOn S (∑ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact suppOn_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact suppOn_add (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma suppOn_mono {S T : Finset (Fin n)} (hST : S ⊆ T) {X : MOp n} (h : SuppOn S X) : SuppOn T X :=
  fun R hR => (h R hR).trans hST

lemma suppOn_smul_zero_or {S : Finset (Fin n)} (c : ℂ) (X : MOp n) (h : c ≠ 0 → SuppOn S X) :
    SuppOn S (c • X) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]; exact suppOn_zero S
  · exact suppOn_smul c (h hc)

/-! ### Local maps act locally -/

lemma app_sum {ι : Type} (s : Finset ι) (K : ι → SOp n) (X : MOp n) :
    app (∑ i ∈ s, K i) X = ∑ i ∈ s, app (K i) X := by
  induction s using Finset.induction_on with
  | empty => ext i j; simp [app, applySuper]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, app_add, ih]

lemma app_add_right (K : SOp n) (X Y : MOp n) : app K (X + Y) = app K X + app K Y := by
  ext i j; simp only [app, applySuper, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma app_smul_right (K : SOp n) (c : ℂ) (X : MOp n) : app K (c • X) = c • app K X := by
  ext i j
  simp only [app, applySuper, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _; ring

lemma app_zero_right (K : SOp n) : app K (0 : MOp n) = 0 := by
  ext i j; simp [app, applySuper]

lemma app_sum_right {ι : Type} (K : SOp n) (s : Finset ι) (X : ι → MOp n) :
    app K (∑ i ∈ s, X i) = ∑ i ∈ s, app K (X i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, app_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, app_add_right, ih]

lemma adj_expand (K : SOp n) :
    adjHS K = ∑ A : Pauli n, ∑ B : Pauli n, star (chi K A B) • lr (pm A) (pm B) := by
  conv_lhs => rw [sop_expand K]
  unfold adjHS
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro A _
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro B _
  rw [Matrix.conjTranspose_smul]
  have := adj_lr (pm A) (pm B)
  unfold adjHS at this
  rw [this, pm_herm, pm_herm]

lemma app_adj_eq (K : SOp n) (X : MOp n) :
    app (adjHS K) X = ∑ A : Pauli n, ∑ B : Pauli n, star (chi K A B) • (pm A * X * pm B) := by
  rw [adj_expand, app_sum]
  apply Finset.sum_congr rfl; intro A _
  rw [app_sum]
  apply Finset.sum_congr rfl; intro B _
  rw [app_smul, app_lr]

lemma app_adj_pauli (e : Finset (Fin n)) (K : SOp n) (hK : SupOpOn e K) (P : Pauli n)
    (hP : Disjoint (support P) e) : app (adjHS K) (pm P) = pm P * app (adjHS K) 1 := by
  rw [app_adj_eq, app_adj_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro B _
  by_cases hc : chi K A B = 0
  · rw [hc, star_zero, zero_smul, zero_smul, Matrix.mul_zero]
  · have hs := hK A B hc
    have hA : support A ⊆ e := (Finset.subset_union_left).trans hs
    rw [Matrix.mul_smul, Matrix.mul_one, pm_comm A P (disj_of_supp A P e hA hP), ← Matrix.mul_assoc]

/-- A local map whose adjoint kills the identity kills operators supported away from its region. -/
lemma app_adj_disjoint (e : Finset (Fin n)) (K : SOp n) (hK : SupOpOn e K) (h1 : app (adjHS K) 1 = 0)
    (B : Finset (Fin n)) (X : MOp n) (hX : SuppOn B X) (hBe : Disjoint B e) : app (adjHS K) X = 0 := by
  rw [op_expand X, app_sum_right]
  apply Finset.sum_eq_zero
  intro P _
  rw [app_smul_right]
  by_cases hc : pauliCoefficient X P = 0
  · rw [hc, zero_smul]
  · have hPB := hX P hc
    rw [app_adj_pauli e K hK P (Finset.disjoint_of_subset_left hPB hBe), h1, Matrix.mul_zero, smul_zero]

/-- A local map enlarges the support by at most its region. -/
lemma app_adj_supp (e : Finset (Fin n)) (K : SOp n) (hK : SupOpOn e K)
    (B : Finset (Fin n)) (X : MOp n) (hX : SuppOn B X) : SuppOn (B ∪ e) (app (adjHS K) X) := by
  rw [op_expand X, app_sum_right]
  apply suppOn_sum
  intro P _
  rw [app_smul_right]
  apply suppOn_smul_zero_or
  intro hc
  have hPB := hX P hc
  rw [app_adj_eq]
  apply suppOn_sum
  intro A _
  apply suppOn_sum
  intro C _
  apply suppOn_smul_zero_or
  intro hχ
  have hχ' : chi K A C ≠ 0 := by
    intro h0; apply hχ; rw [h0, star_zero]
  have hs := hK A C hχ'
  intro R hR
  have := coef_mul3 A P C R hR
  intro i hi
  have hi' := this hi
  simp only [Finset.mem_union] at hi' ⊢
  rcases hi' with (h | h) | h
  · right; exact hs (Finset.mem_union_left _ h)
  · left; exact hPB h
  · right; exact hs (Finset.mem_union_right _ h)

/-! ### The support decomposition -/

lemma app_mul (M N : SOp n) (X : MOp n) : app (M * N) X = app M (app N X) := by
  have hv : ∀ (K : SOp n) (Y : MOp n) (a b : Qubits n),
      app K Y a b = (K *ᵥ (fun p : Qubits n × Qubits n => Y p.1 p.2)) (a, b) := by
    intro K Y a b
    simp only [app, applySuper, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  ext i j
  rw [hv, hv M, ← Matrix.mulVec_mulVec]
  congr 2
  funext p
  rw [hv N]

lemma hsNorm_sum_le {ι : Type} (s : Finset ι) (X : ι → MOp n) :
    hsNorm (∑ i ∈ s, X i) ≤ ∑ i ∈ s, hsNorm (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [hsNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hsNorm_add_le _ _).trans (by linarith)

lemma norm22_nonneg (K : SOp n) : 0 ≤ norm22 K := by
  have h := le_norm22 K 1
  have h1 : 0 < hsNorm (1 : MOp n) := by
    have h3 := entry_le_hsNorm (1 : MOp n) (fun _ => false) (fun _ => false)
    rw [Matrix.one_apply_eq, norm_one] at h3
    linarith
  by_contra hc
  push Not at hc
  have := hsNorm_nonneg (app K 1)
  nlinarith

section Decomp

variable (k : ℕ) (K : Finset (Fin n) → SOp n) (A : Finset (Fin n)) (Q : MOp n)

/-- The pieces `Q_{m,B}`. -/
noncomputable def Qs : ℕ → Finset (Fin n) → MOp n
  | 0 => fun B => if B = A then Q else 0
  | m + 1 => fun B' => ∑ B : Finset (Fin n),
      ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e ∧ B ∪ e = B'),
        app (adjHS (K e)) (Qs m B)

variable {k K A Q}

lemma Qs_supp (hK : ∀ e ∈ regions n k, SupOpOn e (K e) ∧ app (adjHS (K e)) 1 = 0)
    (hQ : SuppOn A Q) : ∀ m B, SuppOn B (Qs k K A Q m B)
  | 0, B => by
      simp only [Qs]
      split_ifs with h
      · subst h; exact hQ
      · exact suppOn_zero B
  | m + 1, B' => by
      simp only [Qs]
      apply suppOn_sum; intro B _
      apply suppOn_sum; intro e he
      simp only [Finset.mem_filter] at he
      have := app_adj_supp e (K e) (hK e he.1).1 B _ (Qs_supp hK hQ m B)
      rwa [he.2.2] at this

lemma Qs_card (hk : 1 ≤ k) (q : ℕ) (hA : A.card ≤ q) :
    ∀ m B, Qs k K A Q m B ≠ 0 → B.card ≤ q + (k - 1) * m
  | 0, B, h => by
      simp only [Qs] at h
      split_ifs at h with hB
      · subst hB; simpa using hA
      · exact absurd rfl h
  | m + 1, B', h => by
      simp only [Qs] at h
      obtain ⟨B, _, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨e, he, hBe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB
      simp only [Finset.mem_filter, regions, Finset.mem_univ, true_and] at he
      have hQm : Qs k K A Q m B ≠ 0 := by
        intro h0; apply hBe; rw [h0, app_zero_right]
      have ih := Qs_card hk q hA m B hQm
      have hinter : 1 ≤ (B ∩ e).card := by
        rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, not_not]
        exact Finset.not_disjoint_iff_nonempty_inter.mp he.2.1
      have hu := Finset.card_union_add_card_inter B e
      rw [he.2.2] at hu
      have : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := by ring
      omega

/-- Regrouping a double sum by the union `B ∪ e`. -/
lemma regroup {M : Type} [AddCommMonoid M] (f : Finset (Fin n) → Finset (Fin n) → M) :
    ∑ B : Finset (Fin n), ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e), f B e =
      ∑ B' : Finset (Fin n), ∑ B : Finset (Fin n),
        ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e ∧ B ∪ e = B'), f B e := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin n))))
    (t := (Finset.univ : Finset (Finset (Fin n))))]
  apply Finset.sum_congr rfl
  intro B _
  rw [← Finset.sum_fiberwise ((regions n k).filter (fun e => ¬ Disjoint B e)) (fun e => B ∪ e)]
  apply Finset.sum_congr rfl
  intro B' _
  rw [Finset.filter_filter]

lemma app_one (X : MOp n) : app (1 : SOp n) X = X := by
  ext i j
  simp only [app, applySuper, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [Ne.symm hb]
  · simp

lemma Qs_sum (hK : ∀ e ∈ regions n k, SupOpOn e (K e) ∧ app (adjHS (K e)) 1 = 0)
    (hQ : SuppOn A Q) :
    ∀ m, app ((adjHS (∑ e ∈ regions n k, K e)) ^ m) Q = ∑ B : Finset (Fin n), Qs k K A Q m B
  | 0 => by
      rw [pow_zero, app_one]
      simp only [Qs]
      rw [Finset.sum_ite_eq']
      simp
  | m + 1 => by
      rw [pow_succ', app_mul, Qs_sum hK hQ m, app_sum_right]
      have hL : adjHS (∑ e ∈ regions n k, K e) = ∑ e ∈ regions n k, adjHS (K e) := by
        unfold adjHS; rw [Matrix.conjTranspose_sum]
      rw [hL]
      simp only [app_sum]
      have hdrop : ∀ B : Finset (Fin n), ∑ e ∈ regions n k, app (adjHS (K e)) (Qs k K A Q m B) =
          ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e), app (adjHS (K e)) (Qs k K A Q m B) := by
        intro B
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hd : Disjoint B e
        · rw [if_neg (not_not.mpr hd)]
          exact app_adj_disjoint e (K e) (hK e he).1 (hK e he).2 B _ (Qs_supp hK hQ m B) hd
        · rw [if_pos hd]
      simp only [hdrop]
      rw [regroup (k := k)]
      rfl

lemma alpha_nonneg : 0 ≤ ⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e)) :=
  Real.iSup_nonneg (fun u => Finset.sum_nonneg (fun e _ => norm22_nonneg _))

lemma sum_meet_le (B : Finset (Fin n)) :
    ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e), norm22 (adjHS (K e)) ≤
      B.card * ⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e)) := by
  set α := ⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e))
  have h1 : ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e), norm22 (adjHS (K e)) ≤
      ∑ u ∈ B, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e)) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e _
    by_cases hd : Disjoint B e
    · rw [if_neg (not_not.mpr hd)]
      exact Finset.sum_nonneg (fun u _ => by split_ifs <;> simp [norm22_nonneg])
    · rw [if_pos hd]
      obtain ⟨u, hu⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hd
      rw [Finset.mem_inter] at hu
      have := Finset.single_le_sum (f := fun u => if u ∈ e then norm22 (adjHS (K e)) else 0)
        (fun u _ => by split_ifs <;> simp [norm22_nonneg]) hu.1
      simp only [if_pos hu.2] at this
      exact this
  have h2 : ∑ u ∈ B, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e)) ≤ ∑ _u ∈ B, α := by
    apply Finset.sum_le_sum
    intro u _
    exact le_ciSup (f := fun u : Fin n => ∑ e ∈ (regions n k).filter (fun e => u ∈ e),
      norm22 (adjHS (K e))) (Finite.bddAbove_range _) u
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

lemma Qs_norm (hk : 1 ≤ k) (hK : ∀ e ∈ regions n k, SupOpOn e (K e) ∧ app (adjHS (K e)) 1 = 0)
    (hQ : SuppOn A Q) (q : ℕ) (hA : A.card ≤ q) :
    ∀ m, ∑ B : Finset (Fin n), hsNorm (Qs k K A Q m B) ≤ hsNorm Q *
      ∏ j ∈ Finset.range m, (((q + (k - 1) * j : ℕ) : ℝ) *
        ⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e)))
  | 0 => by
      simp only [Qs, Finset.prod_range_zero, mul_one]
      rw [show (∑ B : Finset (Fin n), hsNorm (if B = A then Q else 0)) =
          ∑ B : Finset (Fin n), if B = A then hsNorm Q else 0 by
        apply Finset.sum_congr rfl; intro B _; split_ifs <;> simp [hsNorm]]
      rw [Finset.sum_ite_eq']
      simp
  | m + 1 => by
      set α := ⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e)) with hα
      have hα0 : 0 ≤ α := alpha_nonneg
      have ih := Qs_norm hk hK hQ q hA m
      have step1 : ∑ B' : Finset (Fin n), hsNorm (Qs k K A Q (m + 1) B') ≤
          ∑ B : Finset (Fin n), ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e),
            hsNorm (app (adjHS (K e)) (Qs k K A Q m B)) := by
        rw [regroup (k := k)]
        apply Finset.sum_le_sum
        intro B' _
        simp only [Qs]
        refine (hsNorm_sum_le _ _).trans (Finset.sum_le_sum (fun B _ => hsNorm_sum_le _ _))
      have step2 : ∀ B : Finset (Fin n), ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e),
          hsNorm (app (adjHS (K e)) (Qs k K A Q m B)) ≤
            ((q + (k - 1) * m : ℕ) : ℝ) * α * hsNorm (Qs k K A Q m B) := by
        intro B
        calc ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e), hsNorm (app (adjHS (K e)) (Qs k K A Q m B))
            ≤ ∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e),
                norm22 (adjHS (K e)) * hsNorm (Qs k K A Q m B) :=
              Finset.sum_le_sum (fun e _ => le_norm22 _ _)
          _ = (∑ e ∈ (regions n k).filter (fun e => ¬ Disjoint B e), norm22 (adjHS (K e))) *
                hsNorm (Qs k K A Q m B) := by rw [Finset.sum_mul]
          _ ≤ (B.card * α) * hsNorm (Qs k K A Q m B) :=
              mul_le_mul_of_nonneg_right (sum_meet_le B) (hsNorm_nonneg _)
          _ ≤ ((q + (k - 1) * m : ℕ) : ℝ) * α * hsNorm (Qs k K A Q m B) := by
              by_cases h0 : Qs k K A Q m B = 0
              · rw [h0]; simp [hsNorm]
              · have hc := Qs_card hk q hA m B h0
                have hc' : (B.card : ℝ) ≤ ((q + (k - 1) * m : ℕ) : ℝ) := by exact_mod_cast hc
                apply mul_le_mul_of_nonneg_right _ (hsNorm_nonneg _)
                exact mul_le_mul_of_nonneg_right hc' hα0
      refine step1.trans ((Finset.sum_le_sum (fun B _ => step2 B)).trans ?_)
      rw [← Finset.mul_sum, Finset.prod_range_succ]
      have hc0 : 0 ≤ ((q + (k - 1) * m : ℕ) : ℝ) * α := mul_nonneg (by positivity) hα0
      calc ((q + (k - 1) * m : ℕ) : ℝ) * α * ∑ B : Finset (Fin n), hsNorm (Qs k K A Q m B)
          ≤ ((q + (k - 1) * m : ℕ) : ℝ) * α * (hsNorm Q * ∏ j ∈ Finset.range m,
              (((q + (k - 1) * j : ℕ) : ℝ) * α)) := mul_le_mul_of_nonneg_left ih hc0
        _ = _ := by ring

lemma asc_prod (κ : ℕ) (hκ : 1 ≤ κ) :
    ∀ m, ((κ - 1).factorial : ℝ) * ∏ j ∈ Finset.range m, ((κ + j : ℕ) : ℝ) = ((κ - 1 + m).factorial : ℝ)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.prod_range_succ, ← mul_assoc, asc_prod κ hκ m, show κ + m = (κ - 1 + m) + 1 by omega,
        show κ - 1 + (m + 1) = (κ - 1 + m) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring

lemma prod_bound (q k κ : ℕ) (hqκ : q ≤ k * κ) (m : ℕ) :
    ∏ j ∈ Finset.range m, ((q + (k - 1) * j : ℕ) : ℝ) ≤
      (k : ℝ) ^ m * ∏ j ∈ Finset.range m, ((κ + j : ℕ) : ℝ) := by
  have e : (k : ℝ) ^ m * ∏ j ∈ Finset.range m, ((κ + j : ℕ) : ℝ) =
      ∏ j ∈ Finset.range m, ((k : ℝ) * ((κ + j : ℕ) : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [e]
  apply Finset.prod_le_prod (fun j _ => by positivity)
  intro j _
  have h : q + (k - 1) * j ≤ k * (κ + j) := by
    have h1 : (k - 1) * j ≤ k * j := Nat.mul_le_mul_right j (Nat.sub_le k 1)
    rw [Nat.mul_add]; omega
  have h' : ((q + (k - 1) * j : ℕ) : ℝ) ≤ ((k * (κ + j) : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_mul] at h'
  exact h'

end Decomp

end L43Aux

open L43Aux RobustLindbladLearn LindbladTolerant.Testing in
/-- Lemma 4.3 (arXiv:2606.23652v2, p. 28). -/
theorem solution (n k : ℕ) (hk : 1 ≤ k) (K : Finset (Fin n) → SOp n)
    (hK : ∀ e ∈ regions n k, SupOpOn e (K e) ∧ app (adjHS (K e)) 1 = 0)
    (q : ℕ) (hq : 1 ≤ q) (A : Finset (Fin n)) (hA : A.card ≤ q) (Q : MOp n) (hQ : SuppOn A Q)
    (m : ℕ) :
    ∃ Qm : Finset (Fin n) → MOp n,
      app ((adjHS (∑ e ∈ regions n k, K e)) ^ m) Q = ∑ B : Finset (Fin n), Qm B ∧
      (∀ B, SuppOn B (Qm B)) ∧ (∀ B, Qm B ≠ 0 → B.card ≤ q + (k - 1) * m) ∧
      ∑ B : Finset (Fin n), hsNorm (Qm B) ≤ hsNorm Q *
        ((⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e))) * k) ^ m *
        ((Nat.factorial (m + (q + k - 1) / k - 1) : ℝ) /
          (Nat.factorial ((q + k - 1) / k - 1) : ℝ)) := by
  refine ⟨Qs k K A Q m, Qs_sum hK hQ m, Qs_supp hK hQ m, Qs_card hk q hA m, ?_⟩
  refine (Qs_norm hk hK hQ q hA m).trans ?_
  set α := ⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e)) with hα
  have hα0 : 0 ≤ α := alpha_nonneg
  set κ := (q + k - 1) / k with hκ
  have hκ1 : 1 ≤ κ := by
    rw [hκ, Nat.le_div_iff_mul_le (by omega)]; omega
  have hqκ : q ≤ k * κ := by
    have h1 := Nat.div_add_mod (q + k - 1) k
    have h2 := Nat.mod_lt (q + k - 1) (show 0 < k by omega)
    rw [← hκ] at h1
    omega
  have hprod : ∏ j ∈ Finset.range m, (((q + (k - 1) * j : ℕ) : ℝ) * α) =
      α ^ m * ∏ j ∈ Finset.range m, ((q + (k - 1) * j : ℕ) : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_comm]
  rw [hprod]
  have hfac := asc_prod κ hκ1 m
  have hfpos : (0 : ℝ) < ((κ - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hpb := prod_bound q k κ hqκ m
  have hQ0 := hsNorm_nonneg Q
  rw [show m + κ - 1 = κ - 1 + m by omega, ← hfac]
  rw [mul_div_cancel_left₀ _ hfpos.ne', mul_pow]
  rw [show hsNorm Q * (α ^ m * (k : ℝ) ^ m) * ∏ j ∈ Finset.range m, ((κ + j : ℕ) : ℝ) =
    hsNorm Q * (α ^ m * ((k : ℝ) ^ m * ∏ j ∈ Finset.range m, ((κ + j : ℕ) : ℝ))) by ring]
  apply mul_le_mul_of_nonneg_left _ hQ0
  exact mul_le_mul_of_nonneg_left hpb (pow_nonneg hα0 m)
