-- Prove2me | solution 1 for LocalLindbladLearn.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:03:53.003137+00:00
-- url     : https://prove2.me/submissions/6be030e6-f2d6-4cfa-9a7d-16787eb59261

import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_b0.hex_4e.Def_LocalLindbladLearn_Recovery

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing LocalLindbladLearn

namespace LocalCounting

variable {n k : ℕ}

lemma supported_count (A : Finset (Pauli n × Pauli n)) (T : Finset (Fin n))
    (h : ∀ p ∈ A, pairSupport p.1 p.2 ⊆ T) :
    A.card ≤ 16^T.card := by
  have he : A ⊆ localLabels T ×ˢ localLabels T := by
    intro p hp
    have hs := h p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.subset_union_left.trans hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right.trans hs⟩⟩
  have hT : (localLabels T).card = 4 ^ T.card := PL.card_support_subset T
  refine (Finset.card_le_card he).trans ?_
  rw [Finset.card_product, hT, ← mul_pow]
  exact le_rfl

lemma tk_count (n k : ℕ) (hn : 1 ≤ n) :
    ((Tk n k).card : ℝ) ≤ Real.exp 16 * (n : ℝ)^k := by
  let S (p : Pauli n × Pauli n) := pairSupport p.1 p.2
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by positivity
  calc
    _ = ∑ p ∈ Tk n k, (1 : ℝ) := by simp
    _ = ∑ T, ∑ p ∈ Tk n k with S p = T, (1 : ℝ) :=
      (Finset.sum_fiberwise (Tk n k) S (fun _ => (1 : ℝ))).symm
    _ ≤ ∑ T : Finset (Fin n), (16 / (n : ℝ))^T.card * (n : ℝ)^k := by
      apply Finset.sum_le_sum
      intro T _
      by_cases ht : T.card ≤ k
      · have h := supported_count ((Tk n k).filter (fun p => S p = T)) T (by
          intro p hp
          exact (show S p = T from (Finset.mem_filter.mp hp).2).subset)
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        refine (show (((Tk n k).filter fun p => S p = T).card : ℝ) ≤ 16 ^ T.card by
          exact_mod_cast h).trans ?_
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn₁ ht) (by positivity)
      · have he : ((Tk n k).filter (fun p => S p = T)) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
          exact ht (he ▸ (show (S p).card ≤ k from (Finset.mem_filter.mp hp').2))
        rw [he, Finset.sum_empty]
        positivity
    _ = (1 + 16 / (n : ℝ))^n * (n : ℝ)^k := by
      rw [← Finset.sum_mul]
      have he := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => 16 / (n : ℝ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at he
      rw [he]
    _ ≤ _ := by
      have h : 1 + 16 / (n : ℝ) ≤ Real.exp (16 / (n : ℝ)) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      refine mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) h n).trans ?_) (by positivity)
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn₀.ne']

lemma count_candidates (n k : ℕ) :
    (candidates n k).card ≤ (Tk n k).card := by
  classical
  apply Finset.card_le_card
  rintro ⟨b, d⟩ hp
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change pairWeight b d ≤ k
  rcases (show IsCandidate k b d from (Finset.mem_filter.mp hp).2) with h | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact (Finset.mem_filter.mp h).2.2.2.2
  · simpa [pairWeight, pairSupport, support, weight] using (Finset.mem_filter.mp h).2.2
  · simpa [pairWeight, pairSupport, support, weight] using (Finset.mem_filter.mp h).2.2

lemma pnk_count (n k : ℕ) : (Pnk n k).card ≤ (Tk n k).card := by
  apply Finset.card_le_card_of_injOn (fun b => (b,b))
  · intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [pairWeight, pairSupport, weight] using (Finset.mem_filter.mp hb).2.2
  · exact fun a _ b _ h => congrArg Prod.fst h

lemma included {p q : Pauli n × Pauli n} (h : q ∈ aliases k p.1 p.2) :
    pairSupport p.1 p.2 ⊆ pairSupport q.1 q.2 := by
  obtain ⟨_, hu, _, hr⟩ := Finset.mem_filter.mp h
  intro i hi
  have he : q.1 i = p.1 i := by simpa [restrict, hi] using congrFun hr i
  have hl (a b c : Fin 4) :
      ofBits (zBit a + zBit b) (xBit a + xBit b) =
        ofBits (zBit a + zBit c) (xBit a + xBit c) → b = c := by
    revert a b c
    decide
  have he' : q.2 i = p.2 i := hl (p.1 i) _ _ (by
    simpa only [pxor, he] using congrFun hu i)
  simpa only [pairSupport, Finset.mem_union, support, Finset.mem_filter, he, he'] using hi

lemma alias_total (n k : ℕ) :
    ∑ p ∈ candidates n k, (aliases k p.1 p.2).card ≤ (Tk n k).card * 16^k := by
  have h (p : Pauli n × Pauli n) : (aliases k p.1 p.2).card =
      ∑ q ∈ Gammak n k, if q ∈ aliases k p.1 p.2 then 1 else 0 := by
    rw [← Finset.card_filter]
    have he : (Gammak n k).filter (fun q => q ∈ aliases k p.1 p.2) = aliases k p.1 p.2 :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
    rw [he]
  simp_rw [h]
  rw [Finset.sum_comm]
  have hG : Gammak n k ⊆ Tk n k := fun _ hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2.2.2⟩
  calc
    _ ≤ ∑ _ ∈ Gammak n k, 16 ^ k := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← Finset.card_filter]
      refine (supported_count _ (pairSupport q.1 q.2) ?_).trans
        (Nat.pow_le_pow_right (by decide) (Finset.mem_filter.mp hq).2.2.2.2)
      intro p hp
      exact included (Finset.mem_filter.mp hp).2
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card hG)

lemma cost_both (n k : ℕ) (D : ℕ) (η : ℝ) (L : Pauli n → Pauli n → ℝ) :
    alg2Cost n k ≤ 6 * ((Tk n k).card * 16^k) ∧
    alg3Cost k D η L ≤ 6 * ((Tk n k).card * 16^k) := by
  classical
  let B := (Tk n k).card * 16^k
  have ht : (Tk n k).card ≤ B :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hk' : k ≤ B := by
    have h₁ : 1 ≤ (Tk n k).card := Finset.card_pos.mpr
      ⟨(0,0), by simp [Tk, pairWeight, pairSupport, support]⟩
    exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 16) k).trans
      (Nat.le_mul_of_pos_left _ h₁))
  have hp := (pnk_count n k).trans ht
  have hc := count_candidates n k
  have ha := alias_total n k
  have hs : ∑ _ ∈ candidates n k, (16 : ℕ)^k ≤ B := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  have hd (p : Pauli n × Pauli n) (h : p ∈ candidates n k) :
      pairWeight p.1 p.2 ≤ k := by
    rcases (Finset.mem_filter.mp h).2 with h | ⟨h,h'⟩ | ⟨h,h'⟩
    · exact (Finset.mem_filter.mp h).2.2.2.2
    · rw [h]
      simpa [pairWeight, pairSupport, support, weight] using (Finset.mem_filter.mp h').2.2
    · rw [h]
      simpa [pairWeight, pairSupport, support, weight] using (Finset.mem_filter.mp h').2.2
  have he : ∑ p ∈ candidates n k, 4^pairWeight p.1 p.2 ≤ B :=
    (Finset.sum_le_sum fun p h => (Nat.pow_le_pow_right (by decide : 0 < 4) (hd p h)).trans
      (Nat.pow_le_pow_left (by decide : 4 ≤ 16) k)).trans hs
  have hi : ∑ p ∈ candidates n k,
      (if alg3Retained k D η L p.1 p.2 then 2^pairWeight p.1 p.2 else 0) ≤ B := by
    refine le_trans ?_ hs
    apply Finset.sum_le_sum
    intro p h
    split
    · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hd p h)).trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 16) k)
    · exact Nat.zero_le _
  have hj : ∑ p ∈ candidates n k,
      ((aliases k p.1 p.2).filter (fun q => alg3Retained k D η L q.1 q.2)).card ≤ B :=
    (Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _).trans ha
  simp only [alg2Cost, alg3Cost, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

lemma recovery_cost (n k : ℕ) (hn : 1 ≤ n) (D : ℕ) (η : ℝ) (L : Pauli n → Pauli n → ℝ) :
    (alg2Cost n k : ℝ) ≤ 6 * Real.exp 16 * 3^(3*k) * (n : ℝ)^k ∧
    (alg3Cost k D η L : ℝ) ≤ 6 * Real.exp 16 * 3^(3*k) * (n : ℝ)^k := by
  have h : ((6 * ((Tk n k).card * 16^k) : ℕ) : ℝ) ≤
      6 * Real.exp 16 * 3^(3*k) * (n : ℝ)^k := by
    push_cast
    rw [pow_mul]
    calc
      _ ≤ 6 * (Real.exp 16 * (n : ℝ)^k * ((3:ℝ)^3)^k) := by
        gcongr
        · exact tk_count n k hn
        · norm_num
      _ = _ := by ring
  have hr := cost_both n k D η L
  exact ⟨(Nat.cast_le.mpr hr.1).trans h, (Nat.cast_le.mpr hr.2).trans h⟩

end LocalCounting

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℕ, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      (alg2Cost n k : ℝ) ≤ C * (3 : ℝ) ^ (c₀ * k) * (n : ℝ) ^ k ∧
        ∀ (D : ℕ) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ),
          (alg3Cost k D η Lhat : ℝ) ≤ C * (3 : ℝ) ^ (c₀ * k) * (1 + (D : ℝ)) * (n : ℝ) ^ k := by
  refine ⟨6 * Real.exp 16, by positivity, 3, ?_⟩
  intro n k hn _
  refine ⟨(LocalCounting.recovery_cost n k hn 0 0 0).1, ?_⟩
  intro D η L
  refine (LocalCounting.recovery_cost n k hn D η L).2.trans ?_
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (by simp)) (by positivity)
