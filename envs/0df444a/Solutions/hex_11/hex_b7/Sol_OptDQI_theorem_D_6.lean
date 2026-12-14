-- Prove2me | solution 1 for OptDQI.theorem_D_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:36:38.368995+00:00
-- url     : https://prove2.me/submissions/bbfd97cb-4299-4c07-a759-b9dddb17904f

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

open OptDQI
open Polynomial

namespace P2M_11b79455

variable {F : Type*} [Field F]

lemma degZ_ne {p : F[X]} (hp : p ≠ 0) : degZ p = (p.natDegree : ℤ) := by
  unfold degZ; simp [hp]

lemma degZ_zero' : degZ (0 : F[X]) = -1 := by
  unfold degZ; simp

lemma ne_of_degZ_nonneg {p : F[X]} (h : 0 ≤ degZ p) : p ≠ 0 := by
  intro hp; subst hp; rw [degZ_zero'] at h; omega

lemma degZ_mod_lt (p : F[X]) {q : F[X]} (hq : q ≠ 0) : degZ (p % q) < degZ q := by
  rw [degZ_ne hq]
  by_cases hr : p % q = 0
  · rw [hr, degZ_zero']; omega
  · rw [degZ_ne hr]
    have := Polynomial.natDegree_lt_natDegree hr (Polynomial.degree_mod_lt p hq)
    omega

lemma natDeg_div {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : q.natDegree ≤ p.natDegree) :
    p / q ≠ 0 ∧ q.natDegree + (p / q).natDegree = p.natDegree := by
  have hdeg : q.degree ≤ p.degree := by
    rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hq]
    exact_mod_cast hpq
  have hne : p / q ≠ 0 := by
    intro h
    rw [Polynomial.div_eq_zero_iff hq] at h
    exact absurd hdeg (not_le.mpr h)
  refine ⟨hne, ?_⟩
  have := Polynomial.degree_add_div hq hdeg
  rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hq,
    Polynomial.degree_eq_natDegree hne] at this
  exact_mod_cast this

/-- `e j = deg R_{j-1}`. -/
noncomputable def e (A B : F[X]) (j : ℕ) : ℤ := degZ (peeaSeq A B j)

lemma peeaSeq_ss (A B : F[X]) (j : ℕ) :
    peeaSeq A B (j + 2) = peeaSeq A B j % peeaSeq A B (j + 1) := rfl

section run

variable {A B : F[X]} {n k : ℕ}

lemma A_ne (hA : degZ A = n) : A ≠ 0 := by
  apply ne_of_degZ_nonneg; omega

lemma natDeg_A (hA : degZ A = n) : A.natDegree = n := by
  have := A_ne hA
  rw [degZ_ne this] at hA; omega

lemma seq_ne (hA : degZ A = n) (hk : IsHalfRun A B k) : ∀ j ≤ k, peeaSeq A B j ≠ 0 := by
  intro j hj
  cases j with
  | zero => exact A_ne hA
  | succ i =>
    apply ne_of_degZ_nonneg
    have := hk.2 i (by omega)
    omega

lemma e_dec (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) :
    ∀ j ≤ k, e A B (j + 1) < e A B j := by
  intro j hj
  cases j with
  | zero => simp only [e]; show degZ B < degZ A; omega
  | succ i =>
    simp only [e]
    show degZ (peeaSeq A B i % peeaSeq A B (i + 1)) < degZ (peeaSeq A B (i + 1))
    exact degZ_mod_lt _ (seq_ne hA hk (i + 1) hj)

lemma quot_facts (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) (j : ℕ)
    (hj : j + 1 ≤ k) :
    peeaQuot A B (j + 1) ≠ 0 ∧
      ((peeaQuot A B (j + 1)).natDegree : ℤ) = e A B j - e A B (j + 1) := by
  have h0 := seq_ne hA hk j (by omega)
  have h1 := seq_ne hA hk (j + 1) hj
  have hd := e_dec hA hB hk j (by omega)
  simp only [e] at hd
  rw [degZ_ne h0, degZ_ne h1] at hd
  obtain ⟨hne, hdeg⟩ := natDeg_div h0 h1 (by omega)
  refine ⟨hne, ?_⟩
  simp only [e]
  rw [degZ_ne h0, degZ_ne h1]
  show (((peeaSeq A B j / peeaSeq A B (j + 1))).natDegree : ℤ) = _
  omega

lemma stage1_eq (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) (j : ℕ)
    (hj : j + 1 ≤ k) : stage1 A B (j + 1) = e A B j - e A B (j + 1) + 1 := by
  unfold stage1; rw [(quot_facts hA hB hk j hj).2]

lemma stage4_eq (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) (j : ℕ)
    (hj : j + 1 ≤ k) : stage4 A B (j + 1) = e A B j - e A B (j + 1) + 1 := by
  unfold stage4; rw [(quot_facts hA hB hk j hj).2]

lemma quotDeg_eq (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) (j : ℕ)
    (hj : j + 1 ≤ k) : quotDeg A B (j + 1) = e A B j - e A B (j + 1) := by
  show degZ (peeaQuot A B (j + 1)) = _
  rw [degZ_ne (quot_facts hA hB hk j hj).1, (quot_facts hA hB hk j hj).2]

lemma stage3_one : stage3 A B 1 = 1 := rfl

lemma stage3_ss (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) (j : ℕ)
    (hj : j + 1 ≤ k) : stage3 A B (j + 2) = e A B j - e A B (j + 1) := by
  show quotDeg A B (j + 1) = _
  exact quotDeg_eq hA hB hk j hj

lemma degRed_eq (j : ℕ) : degRed A B (j + 1) = e A B (j + 1) - e A B (j + 2) := rfl

lemma halfStage2_lt (i : ℕ) (hi : i ≠ k) : halfStage2 A B k i = degRed A B i := by
  unfold halfStage2; simp [hi]

lemma halfStage2_top : halfStage2 A B k k = e A B k - ((A.natDegree / 2 : ℕ) : ℤ) + 1 := by
  unfold halfStage2; simp [e]

/-- partial sums strictly below the last iteration -/
lemma partial_sum (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) :
    ∀ K : ℕ, K + 2 ≤ k →
      ∑ i ∈ Finset.Icc 1 (K + 1),
          (stage1 A B i + halfStage2 A B k i + stage3 A B i + stage4 A B i) =
        3 * e A B 0 + e A B 1 - 2 * e A B (K + 1) - e A B K - e A B (K + 2) + 2 * (K + 1) + 1 := by
  intro K
  induction K with
  | zero =>
    intro hK
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
    rw [stage1_eq hA hB hk 0 (by omega), stage4_eq hA hB hk 0 (by omega), stage3_one,
      halfStage2_lt 1 (by omega), degRed_eq 0]
    push_cast
    ring
  | succ K ih =>
    intro hK
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    rw [stage1_eq hA hB hk (K + 1) (by omega), stage4_eq hA hB hk (K + 1) (by omega),
      stage3_ss hA hB hk K (by omega), halfStage2_lt (K + 1 + 1) (by omega), degRed_eq (K + 1)]
    push_cast
    ring

lemma half_formula (hA : degZ A = n) (hB : degZ B < n) (K : ℕ) (hk : IsHalfRun A B (K + 1)) :
    halfCycles A B (K + 1) =
      3 * e A B 0 + e A B 1 - e A B K - 2 * e A B (K + 1) + 2 * ((K : ℤ) + 1) + 2 -
        ((A.natDegree / 2 : ℕ) : ℤ) := by
  unfold halfCycles
  rw [Finset.sum_Icc_succ_top (by omega)]
  rw [stage1_eq hA hB hk K (by omega), stage4_eq hA hB hk K (by omega), halfStage2_top]
  cases K with
  | zero =>
    simp only [zero_add, Finset.Icc_eq_empty_of_lt (show 1 > 0 by omega), Finset.sum_empty]
    rw [stage3_one]
    push_cast
    ring
  | succ K =>
    rw [partial_sum hA hB hk K (by omega), stage3_ss hA hB hk K (by omega)]
    push_cast
    ring

lemma e_le (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) :
    ∀ j, 1 ≤ j → j ≤ k → e A B j ≤ e A B 1 - (j - 1 : ℤ) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have h1 := ih hpos (by omega)
      have h2 := e_dec hA hB hk j (by omega)
      push_cast
      omega

lemma upper (hA : degZ A = n) (hB : degZ B < n) (hk : IsHalfRun A B k) :
    halfCycles A B k ≤ 6 * (((n + 1) / 2 : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    unfold halfCycles
    simp only [zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
    omega
  · obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    rw [half_formula hA hB K hk, natDeg_A hA]
    have hdec := e_dec hA hB hk K (by omega)
    have hle := e_le hA hB hk (K + 1) (by omega) le_rfl
    have hlow := hk.2 K (by omega)
    rw [natDeg_A hA] at hlow
    have he0 : e A B 0 = n := hA
    have he1 : e A B 1 < n := hB
    simp only [e] at hdec hle he0 he1 hlow ⊢
    push_cast at hle
    omega

end run

/-! ## The extremal family: Fibonacci-type polynomials -/

noncomputable def fib : ℕ → F[X]
  | 0 => 0
  | 1 => 1
  | (j + 2) => X * fib (j + 1) + fib j

lemma fib_ss (j : ℕ) : (fib (j + 2) : F[X]) = X * fib (j + 1) + fib j := rfl

lemma fib_monic_aux :
    ∀ j : ℕ, ((fib (j + 1) : F[X]).Monic ∧ (fib (j + 1) : F[X]).natDegree = j) ∧
      ((fib (j + 2) : F[X]).Monic ∧ (fib (j + 2) : F[X]).natDegree = j + 1) := by
  intro j
  induction j with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show (1 : F[X]).Monic; exact monic_one
    · show (1 : F[X]).natDegree = 0; simp
    · show (X * 1 + 0 : F[X]).Monic; simp [monic_X]
    · show (X * 1 + 0 : F[X]).natDegree = 0 + 1; simp
  | succ j ih =>
    obtain ⟨⟨hm1, hd1⟩, hm2, hd2⟩ := ih
    refine ⟨⟨hm2, hd2⟩, ?_⟩
    have hXm : (X * fib (j + 2) : F[X]).Monic := monic_X.mul hm2
    have hXd : (X * fib (j + 2) : F[X]).natDegree = j + 2 := by
      rw [natDegree_mul (X_ne_zero) hm2.ne_zero, natDegree_X, hd2]; ring
    have hlt : (fib (j + 1) : F[X]).degree < (X * fib (j + 2) : F[X]).degree := by
      rw [degree_eq_natDegree hm1.ne_zero, degree_eq_natDegree hXm.ne_zero, hd1, hXd]
      exact_mod_cast (by omega : j < j + 2)
    rw [fib_ss (j + 1)]
    refine ⟨hXm.add_of_left hlt, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hlt, hXd]

lemma fib_monic (j : ℕ) : (fib (j + 1) : F[X]).Monic := (fib_monic_aux j).1.1

lemma fib_natDeg (j : ℕ) : (fib (j + 1) : F[X]).natDegree = j := (fib_monic_aux j).1.2

lemma degZ_fib (j : ℕ) : degZ (fib j : F[X]) = (j : ℤ) - 1 := by
  cases j with
  | zero => show degZ (0 : F[X]) = _; rw [degZ_zero']; simp
  | succ j =>
    rw [degZ_ne (fib_monic j).ne_zero, fib_natDeg]; push_cast; ring

lemma fib_mod (m : ℕ) : (fib (m + 2) : F[X]) % fib (m + 1) = fib m := by
  have hm := fib_monic (F := F) m
  have hdeg : (fib m : F[X]).degree < (fib (m + 1) : F[X]).degree := by
    cases m with
    | zero => show (0 : F[X]).degree < _; rw [degree_zero, degree_eq_natDegree hm.ne_zero]
              exact WithBot.bot_lt_coe _
    | succ m =>
      rw [degree_eq_natDegree (fib_monic m).ne_zero, degree_eq_natDegree hm.ne_zero,
        fib_natDeg, fib_natDeg]
      exact_mod_cast (by omega : m < m + 1)
  have := (div_modByMonic_unique (f := (fib (m + 2) : F[X])) X (fib m) hm
    ⟨by rw [fib_ss]; ring, hdeg⟩).2
  rw [← modByMonic_eq_mod _ hm, this]

lemma peeaSeq_fib (n : ℕ) :
    ∀ j, j ≤ n → peeaSeq (fib (n + 1) : F[X]) (fib n) j = fib (n + 1 - j) ∧
      peeaSeq (fib (n + 1) : F[X]) (fib n) (j + 1) = fib (n - j) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨by rw [h2]; congr 1; omega, ?_⟩
    rw [peeaSeq_ss, h1, h2]
    obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
    have e1 : n + 1 - j = m + 2 := by omega
    have e2 : n - (j + 1) = m := by omega
    rw [e1, hm, e2, fib_mod]

lemma peeaSeq_fib' (n j : ℕ) (hj : j ≤ n + 1) :
    peeaSeq (fib (n + 1) : F[X]) (fib n) j = fib (n + 1 - j) := by
  rcases Nat.lt_or_ge j (n + 1) with h | h
  · exact (peeaSeq_fib n j (by omega)).1
  · obtain rfl : j = n + 1 := by omega
    have := (peeaSeq_fib (F := F) n n le_rfl).2
    rw [this]; simp

lemma e_fib (n j : ℕ) (hj : j ≤ n + 1) :
    e (fib (n + 1) : F[X]) (fib n) j = (n : ℤ) - j := by
  unfold e
  rw [peeaSeq_fib' n j hj, degZ_fib]
  have : ((n + 1 - j : ℕ) : ℤ) = (n : ℤ) + 1 - j := by
    rw [Nat.cast_sub hj]; push_cast; ring
  rw [this]; ring

end P2M_11b79455

open P2M_11b79455 in
theorem solution {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (∀ A B : F[X], degZ A = n → degZ B < n → ∀ k : ℕ, IsHalfRun A B k →
      halfCycles A B k ≤ 6 * (((n + 1) / 2 : ℕ) : ℤ)) ∧
    (∃ A B : F[X], degZ A = n ∧ degZ B < n ∧
      ∃ k : ℕ, IsHalfRun A B k ∧ halfCycles A B k = 6 * (((n + 1) / 2 : ℕ) : ℤ)) := by
  refine ⟨fun A B hA hB k hk => upper hA hB hk, ?_⟩
  refine ⟨fib (n + 1), fib n, ?_, ?_, ?_⟩
  · rw [degZ_fib]; push_cast; ring
  · rw [degZ_fib]; omega
  have hA : degZ (fib (n + 1) : F[X]) = n := by rw [degZ_fib]; push_cast; ring
  have hB : degZ (fib n : F[X]) < n := by rw [degZ_fib]; omega
  have hnat : (fib (n + 1) : F[X]).natDegree = n := fib_natDeg n
  refine ⟨n - n / 2, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have := e_fib (F := F) n (n - n / 2 + 1) (by omega)
      unfold e at this
      rw [this, hnat]
      have h1 : ((n - n / 2 + 1 : ℕ) : ℤ) = (n : ℤ) - ((n / 2 : ℕ) : ℤ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (Nat.div_le_self n 2)]; push_cast; ring
      rw [h1]; omega
    · intro i hi
      have := e_fib (F := F) n (i + 1) (by omega)
      unfold e at this
      rw [this, hnat]
      omega
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      unfold halfCycles
      simp
    · obtain ⟨K, hK⟩ : ∃ K, n - n / 2 = K + 1 := ⟨n - n / 2 - 1, by omega⟩
      have hrun : IsHalfRun (fib (n + 1) : F[X]) (fib n) (K + 1) := by
        refine ⟨?_, ?_⟩
        · have := e_fib (F := F) n (K + 1 + 1) (by omega)
          unfold e at this
          rw [this, hnat]; omega
        · intro i hi
          have := e_fib (F := F) n (i + 1) (by omega)
          unfold e at this
          rw [this, hnat]; omega
      rw [hK, half_formula hA hB K hrun, hnat, e_fib n 0 (by omega), e_fib n 1 (by omega),
        e_fib n K (by omega), e_fib n (K + 1) (by omega)]
      have h4 : (((n + 1) / 2 : ℕ) : ℤ) = (K : ℤ) + 1 := by
        have : (n + 1) / 2 = K + 1 := by omega
        rw [this]; push_cast; ring
      have h5 : ((n / 2 : ℕ) : ℤ) = (n : ℤ) - K - 1 := by
        have : n / 2 = n - (K + 1) := by omega
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      rw [h4, h5]
      push_cast
      ring
