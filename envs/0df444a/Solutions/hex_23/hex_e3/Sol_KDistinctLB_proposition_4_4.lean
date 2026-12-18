-- Prove2me | solution 1 for KDistinctLB.proposition_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:28:11.645729+00:00
-- url     : https://prove2.me/submissions/749a1cac-ead3-4c03-b0a3-eee717c2bedb

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

open Classical

universe u v w

open KDistinctLB

namespace KD44

/-- The analytic estimate: `q^m ≤ (1 + C n²/q) · q(q-1)⋯(q-m+1)`. -/
lemma desc_bound (cq : ℝ) (hcq : 0 < cq) : ∃ C : ℝ, 0 < C ∧ ∀ m n q : ℕ, m ≤ n →
    cq * (n : ℝ) ^ 2 ≤ q → m ≤ q → 0 < q →
    (q : ℝ) ^ m ≤ (1 + C * (n : ℝ) ^ 2 / q) * (q.descFactorial m : ℝ) := by
  set N := ⌈2 / cq⌉₊ with hN
  set Q : ℝ := 4 / cq + 1 with hQ
  have hQ1 : 1 ≤ Q := by
    have : 0 < 4 / cq := by positivity
    linarith
  refine ⟨Real.exp (1 / cq) + 2 * Q ^ N, by positivity, ?_⟩
  intro m n q hmn hq hmq hq0
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hD : (q.descFactorial m : ℝ) = ∏ i ∈ Finset.range m, ((q : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega)]
  have hDpos : (1 : ℝ) ≤ q.descFactorial m := by
    have : 0 < q.descFactorial m := Nat.descFactorial_pos.mpr hmq
    exact_mod_cast this
  by_cases h2m : 2 * m ≤ q
  · have hterm : ∀ i ∈ Finset.range m, (q : ℝ) ≤ (1 + 2 * (i : ℝ) / q) * ((q : ℝ) - i) := by
      intro i hi
      have hi' : (2 * i : ℝ) ≤ q := by
        have := Finset.mem_range.mp hi
        exact_mod_cast (by omega : 2 * i ≤ q)
      have e : (1 + 2 * (i : ℝ) / q) * ((q : ℝ) - i) = q + i * (1 - 2 * i / q) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ (i : ℝ) * (1 - 2 * i / q) :=
        mul_nonneg (Nat.cast_nonneg _) (by rw [sub_nonneg, div_le_one hqR]; exact hi')
      linarith
    have h1 : (q : ℝ) ^ m ≤ (∏ i ∈ Finset.range m, (1 + 2 * (i : ℝ) / q)) * q.descFactorial m := by
      rw [hD, ← Finset.prod_mul_distrib]
      calc (q : ℝ) ^ m = ∏ i ∈ Finset.range m, (q : ℝ) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range m, ((1 + 2 * (i : ℝ) / q) * ((q : ℝ) - i)) :=
            Finset.prod_le_prod (fun i _ => hqR.le) hterm
    have hsum : (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
      have h := Finset.sum_range_id_mul_two m
      have h' : ((∑ i ∈ Finset.range m, i) * 2 : ℕ) = m * (m - 1) := h
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · subst hm0
        simp
      · have : (((∑ i ∈ Finset.range m, i : ℕ) : ℝ)) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast h'
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
        linarith
    have h2 : ∏ i ∈ Finset.range m, (1 + 2 * (i : ℝ) / q) ≤ Real.exp ((m : ℝ) ^ 2 / q) := by
      calc ∏ i ∈ Finset.range m, (1 + 2 * (i : ℝ) / q)
          ≤ ∏ i ∈ Finset.range m, Real.exp (2 * (i : ℝ) / q) :=
            Finset.prod_le_prod (fun i _ => by positivity)
              (fun i _ => by
                have := Real.add_one_le_exp (2 * (i : ℝ) / q)
                linarith)
        _ = Real.exp (∑ i ∈ Finset.range m, 2 * (i : ℝ) / q) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp ((m : ℝ) ^ 2 / q) := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.sum_div, ← Finset.mul_sum]
          apply div_le_div_of_nonneg_right _ hqR.le
          nlinarith
    set y := (m : ℝ) ^ 2 / q with hydef
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ (n : ℝ) ^ 2 / q := by
      apply div_le_div_of_nonneg_right _ hqR.le
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hy2 : (n : ℝ) ^ 2 / q ≤ 1 / cq := by
      rw [div_le_div_iff₀ hqR hcq]
      linarith
    have hexp : Real.exp y ≤ 1 + y * Real.exp y := by
      have h1 := Real.add_one_le_exp (-y)
      have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have h3 := Real.exp_pos y
      nlinarith
    have hey : Real.exp y ≤ Real.exp (1 / cq) := Real.exp_le_exp.mpr (hy1.trans hy2)
    have hD0 : (0 : ℝ) ≤ q.descFactorial m := Nat.cast_nonneg _
    have hn2q : (0 : ℝ) ≤ (n : ℝ) ^ 2 / q := by positivity
    calc (q : ℝ) ^ m ≤ (∏ i ∈ Finset.range m, (1 + 2 * (i : ℝ) / q)) * q.descFactorial m := h1
      _ ≤ Real.exp y * q.descFactorial m := mul_le_mul_of_nonneg_right h2 hD0
      _ ≤ (1 + y * Real.exp (1 / cq)) * q.descFactorial m := by
          apply mul_le_mul_of_nonneg_right _ hD0
          calc Real.exp y ≤ 1 + y * Real.exp y := hexp
            _ ≤ 1 + y * Real.exp (1 / cq) := by
                have := mul_le_mul_of_nonneg_left hey hy0
                linarith
      _ ≤ (1 + (Real.exp (1 / cq) + 2 * Q ^ N) * (n : ℝ) ^ 2 / q) * q.descFactorial m := by
          apply mul_le_mul_of_nonneg_right _ hD0
          have hQN : 0 ≤ 2 * Q ^ N := by positivity
          have e1 : (Real.exp (1 / cq) + 2 * Q ^ N) * (n : ℝ) ^ 2 / q =
              Real.exp (1 / cq) * ((n : ℝ) ^ 2 / q) + 2 * Q ^ N * ((n : ℝ) ^ 2 / q) := by ring
          rw [e1]
          have := mul_le_mul_of_nonneg_left hy1 (Real.exp_pos (1 / cq)).le
          nlinarith [mul_nonneg hQN hn2q]
  · -- small case: `q < 2m`, everything is bounded
    have hm1 : 1 ≤ m := by omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans hm1 hmn)
    have hq2n : (q : ℝ) < 2 * n := by
      have : q < 2 * n := by omega
      exact_mod_cast this
    have hnc : (n : ℝ) < 2 / cq := by
      rw [lt_div_iff₀ hcq]
      nlinarith
    have hqQ : (q : ℝ) ≤ Q := by
      have : (q : ℝ) < 4 / cq := by
        have h4 : 2 * (n : ℝ) < 4 / cq := by
          have : 2 * (2 / cq) = 4 / cq := by ring
          linarith
        linarith
      linarith
    have hmN : m ≤ N := by
      have : (m : ℝ) < 2 / cq := lt_of_le_of_lt (by exact_mod_cast hmn) hnc
      have : (m : ℝ) ≤ N := this.le.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hqm : (q : ℝ) ^ m ≤ Q ^ N :=
      (pow_le_pow_left₀ hqR.le hqQ m).trans (pow_le_pow_right₀ hQ1 hmN)
    have hn2q : (1 : ℝ) / 2 ≤ (n : ℝ) ^ 2 / q := by
      rw [div_le_div_iff₀ (by norm_num) hqR]
      nlinarith
    have hQN : (0 : ℝ) ≤ Q ^ N := by positivity
    have hbig : Q ^ N ≤ 1 + (Real.exp (1 / cq) + 2 * Q ^ N) * (n : ℝ) ^ 2 / q := by
      have e1 : (Real.exp (1 / cq) + 2 * Q ^ N) * (n : ℝ) ^ 2 / q =
          (Real.exp (1 / cq) + 2 * Q ^ N) * ((n : ℝ) ^ 2 / q) := by ring
      rw [e1]
      have hpos : 0 ≤ Real.exp (1 / cq) := (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hn2q (by positivity : (0 : ℝ) ≤ Real.exp (1 / cq) + 2 * Q ^ N)]
    calc (q : ℝ) ^ m ≤ Q ^ N := hqm
      _ ≤ 1 + (Real.exp (1 / cq) + 2 * Q ^ N) * (n : ℝ) ^ 2 / q := hbig
      _ = (1 + (Real.exp (1 / cq) + 2 * Q ^ N) * (n : ℝ) ^ 2 / q) * 1 := (mul_one _).symm
      _ ≤ (1 + (Real.exp (1 / cq) + 2 * Q ^ N) * (n : ℝ) ^ 2 / q) * q.descFactorial m := by
          apply mul_le_mul_of_nonneg_left hDpos
          linarith


variable {n q : ℕ} [NeZero q]

/-- Strings agreeing to `μ` correspond to injective block assignments. -/
noncomputable def agreeEquiv (μ : Setoid (Fin n)) :
    {z : Quotient μ → ZMod q // Function.Injective z} ≃ {y : Inp n q // Agrees μ y} where
  toFun z := ⟨liftZ μ z.1, fun i j => by
    simp only [liftZ]
    exact ⟨fun h => z.2 h, fun h => by rw [h]⟩⟩
  invFun y := ⟨fun B => y.1 (Quotient.out B), fun B B' h => by
    have h1 := (y.2 _ _).mp h
    simp only [blk, Quotient.out_eq] at h1
    exact h1⟩
  left_inv z := by
    apply Subtype.ext
    funext B
    simp only [liftZ, blk, Quotient.out_eq]
  right_inv y := by
    apply Subtype.ext
    funext i
    simp only [liftZ]
    have : blk μ (Quotient.out (blk μ i)) = blk μ i := by simp only [blk, Quotient.out_eq]
    exact (y.2 _ _).mpr this

lemma card_agree (μ : Setoid (Fin n)) :
    Fintype.card {y : Inp n q // Agrees μ y} = q.descFactorial (numBlocks μ) := by
  rw [← Fintype.card_congr (agreeEquiv (q := q) μ),
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, ZMod.card]
  rfl

end KD44

open KD44 in
/-- **Proposition 4.4** (arXiv:2604.05133v2, p. 26). -/
theorem solution :
    ∀ cq : ℝ, 0 < cq → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], cq * (n : ℝ) ^ 2 ≤ q →
      ∀ (M : Type u) [Fintype M] (R : Type v) [Fintype R] (W : Type w) [Fintype W]
        [DecidableEq W] (part : M → Setoid (Fin n)) (pM : M → ℝ),
        (∀ μ, 0 ≤ pM μ) → ∑ μ, pM μ = 1 →
        ∀ (correct : M → R → Prop) (A : QueryAlg n q W R) (T : ℕ),
          (strictProblem (q := q) part pM correct).successProb A T ≤
            (1 + C * (n : ℝ) ^ 2 / q) *
              (relaxedProblem (q := q) part pM correct).successProb A T := by
  intro cq hcq
  obtain ⟨C, hC, hbound⟩ := desc_bound cq hcq
  refine ⟨C, hC, ?_⟩
  intro n q _ hq M _ R _ W _ _ part pM hpM _ correct A T
  set S : M → Inp n q → ℝ := fun μ x =>
    ∑ ρ, if correct μ ρ then ‖app (A.meas ρ) (A.st' x T)‖ ^ 2 else 0 with hSdef
  have hS0 : ∀ μ x, 0 ≤ S μ x := fun μ x =>
    Finset.sum_nonneg (fun ρ _ => by split_ifs <;> positivity)
  have hstrict : (strictProblem (q := q) part pM correct).successProb A T =
      ∑ μ, pM μ / (Fintype.card {y : Inp n q // Agrees (part μ) y} : ℝ) *
        ∑ y : {y : Inp n q // Agrees (part μ) y}, S μ y.1 := by
    simp only [HiddenProblem.successProb, strictProblem]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [Finset.mul_sum]
    rfl
  have hrelax : (relaxedProblem (q := q) part pM correct).successProb A T =
      ∑ μ, pM μ / (q : ℝ) ^ numBlocks (part μ) *
        ∑ z : Quotient (part μ) → ZMod q, S μ (liftZ (part μ) z) := by
    simp only [HiddenProblem.successProb, relaxedProblem]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [Finset.mul_sum]
    rfl
  rw [hstrict, hrelax, Finset.mul_sum]
  refine Finset.sum_le_sum (fun μ _ => ?_)
  have hm : numBlocks (part μ) ≤ n := by
    unfold numBlocks
    exact (Fintype.card_quotient_le _).trans (by simp)
  have hSY : ∑ y : {y : Inp n q // Agrees (part μ) y}, S μ y.1 ≤
      ∑ z : Quotient (part μ) → ZMod q, S μ (liftZ (part μ) z) := by
    rw [← Fintype.sum_equiv (agreeEquiv (q := q) (part μ))
      (fun z => S μ (liftZ (part μ) z.1)) (fun y => S μ y.1) (fun z => rfl)]
    rw [← Finset.sum_subtype (Finset.univ.filter fun z : Quotient (part μ) → ZMod q =>
      Function.Injective z) (by simp) (fun z => S μ (liftZ (part μ) z))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => hS0 _ _)
  have hY := card_agree (q := q) (part μ)
  have hSZ0 : 0 ≤ ∑ z : Quotient (part μ) → ZMod q, S μ (liftZ (part μ) z) :=
    Finset.sum_nonneg (fun _ _ => hS0 _ _)
  have hSY0 : 0 ≤ ∑ y : {y : Inp n q // Agrees (part μ) y}, S μ y.1 :=
    Finset.sum_nonneg (fun _ _ => hS0 _ _)
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hK : 0 ≤ 1 + C * (n : ℝ) ^ 2 / q := by positivity
  by_cases hY0 : Fintype.card {y : Inp n q // Agrees (part μ) y} = 0
  · rw [hY0, Nat.cast_zero, div_zero, zero_mul]
    exact mul_nonneg hK (mul_nonneg (div_nonneg (hpM μ) (by positivity)) hSZ0)
  · have hmq : numBlocks (part μ) ≤ q := by
      by_contra h
      apply hY0
      rw [hY]
      exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have hb := hbound (numBlocks (part μ)) n q hm hq hmq (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [← hY] at hb
    have hYr : (0 : ℝ) < Fintype.card {y : Inp n q // Agrees (part μ) y} := by
      exact_mod_cast Nat.pos_of_ne_zero hY0
    have hqm : (0 : ℝ) < (q : ℝ) ^ numBlocks (part μ) := by positivity
    generalize (Fintype.card {y : Inp n q // Agrees (part μ) y} : ℝ) = Yr at hYr hb ⊢
    generalize ((q : ℝ) ^ numBlocks (part μ)) = Qm at hqm hb ⊢
    generalize (1 + C * (n : ℝ) ^ 2 / q) = K at hK hb ⊢
    generalize (∑ y : {y : Inp n q // Agrees (part μ) y}, S μ y.1) = SY at hSY hSY0 ⊢
    generalize (∑ z : Quotient (part μ) → ZMod q, S μ (liftZ (part μ) z)) = SZ at hSY hSZ0 ⊢
    have hp := hpM μ
    calc pM μ / Yr * SY ≤ pM μ / Yr * SZ :=
          mul_le_mul_of_nonneg_left hSY (div_nonneg hp hYr.le)
      _ = pM μ * SZ / Yr := by ring
      _ ≤ pM μ * SZ * K / Qm := by
          rw [div_le_div_iff₀ hYr hqm]
          have hX : 0 ≤ pM μ * SZ := mul_nonneg hp hSZ0
          nlinarith [mul_le_mul_of_nonneg_left hb hX]
      _ = K * (pM μ / Qm * SZ) := by ring
