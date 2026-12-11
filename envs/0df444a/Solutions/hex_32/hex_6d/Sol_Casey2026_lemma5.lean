-- Prove2me | solution 1 for Casey2026.lemma5
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:24:19.653953+00:00
-- url     : https://prove2.me/submissions/c98726a8-2b53-495a-866b-2c47001f8fc0

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

set_option autoImplicit false

open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C) :
    CorePlus E W ↔
      ∃ P, Supports E P W ∧ Capped E P W ∧ (∀ i c, P.pay i c ≤ P.rem i) ∧
        ∀ c ∉ W, ∑ i ∈ approversIn E Finset.univ c, P.rem i < quota E := by
  classical
  constructor
  · -- Forward: rescale payments so pay ≤ rem' where rem' = bpiPot
    rintro ⟨P, hsupp, hcap, hpow⟩
    obtain ⟨hpaynn, hremnn, hunapp, htot, hlose⟩ := hsupp
    -- d i = bpiPot P W i
    set d : V → ℚ := fun i => bpiPot P W i with hd
    have hdrem : ∀ i, P.rem i ≤ d i := fun i => le_max_left _ _
    have hdnn : ∀ i, 0 ≤ d i := fun i => le_trans (hremnn i) (hdrem i)
    have hdle1 : ∀ i, d i ≤ 1 := by
      intro i
      have hmaxle : maxPay P W i ≤ 1 := by
        unfold maxPay
        rw [Finset.fold_max_le]
        constructor
        · exact zero_le_one
        · intro c hc
          have hle : P.pay i c ≤ ∑ c', P.pay i c' := by
            apply Finset.single_le_sum (fun j _ => hpaynn i j) (Finset.mem_univ c)
          have ht := htot i
          have : P.pay i c ≤ 1 := by
            have hnn := hremnn i
            linarith
          exact this
      show max (P.rem i) (maxPay P W i) ≤ 1
      apply max_le _ hmaxle
      have ht := htot i
      have hsum : 0 ≤ ∑ c, P.pay i c := Finset.sum_nonneg (fun c _ => hpaynn i c)
      linarith
    -- alpha i = if P.rem i = 1 then 0 else (1 - d i)/(1 - P.rem i)
    set α : V → ℚ := fun i => if P.rem i = 1 then 0 else (1 - d i) / (1 - P.rem i) with hα
    have hαnn : ∀ i, 0 ≤ α i := by
      intro i
      unfold α
      split_ifs with h1
      · exact le_rfl
      · apply div_nonneg _ _
        · have := hdle1 i; linarith
        · have := htot i
          have hsum : 0 ≤ ∑ c, P.pay i c := Finset.sum_nonneg (fun c _ => hpaynn i c)
          linarith [show P.rem i < 1 from by
            rcases lt_or_eq_of_le (show P.rem i ≤ 1 by linarith) with h | h
            · exact h
            · exact absurd h h1]
    have hαle1 : ∀ i, α i ≤ 1 := by
      intro i
      unfold α
      split_ifs with h1
      · exact zero_le_one
      · have hlt : P.rem i < 1 := by
          have ht := htot i
          have hsum : 0 ≤ ∑ c, P.pay i c := Finset.sum_nonneg (fun c _ => hpaynn i c)
          rcases lt_or_eq_of_le (show P.rem i ≤ 1 by linarith) with h | h
          · exact h
          · exact absurd h h1
        have hden : (0 : ℚ) < 1 - P.rem i := by linarith
        rw [div_le_one hden]
        have := hdrem i
        linarith
    have hαeq : ∀ i, P.rem i ≠ 1 → α i * (1 - P.rem i) = 1 - d i := by
      intro i hi
      unfold α
      rw [if_neg hi]
      have ht := htot i
      have hsum : 0 ≤ ∑ c, P.pay i c := Finset.sum_nonneg (fun c _ => hpaynn i c)
      have hlt : P.rem i < 1 := by
        rcases lt_or_eq_of_le (show P.rem i ≤ 1 by linarith) with h | h
        · exact h
        · exact absurd h hi
      have hden : (1 : ℚ) - P.rem i ≠ 0 := by linarith
      field_simp
    -- new payment system
    set P' : PaymentSystem V C := ⟨fun i c => α i * P.pay i c, fun i => d i⟩ with hP'
    have hpay' : ∀ i c, P'.pay i c = α i * P.pay i c := fun i c => rfl
    have hrem' : ∀ i, P'.rem i = d i := fun i => rfl
    refine ⟨P', ?_, ?_, ?_, ?_⟩
    · -- Supports
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i c
        rw [hpay']
        exact mul_nonneg (hαnn i) (hpaynn i c)
      · intro i
        rw [hrem']
        exact hdnn i
      · intro i
        apply Finset.sum_eq_zero
        intro c hc
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ.filter (fun c => c ∉ E.approves i))
          (f := fun c => P.pay i c) (by intro c _; exact hpaynn i c)).mp (hunapp i) c hc
        rw [hpay', h0, mul_zero]
      · intro i
        rw [hrem']
        -- goal: d i + ∑ c, α i * P.pay i c = 1
        have hsumα : (∑ c, P'.pay i c) = α i * (∑ c, P.pay i c) := by
          simp only [hpay', Finset.mul_sum]
        rw [hsumα]
        by_cases h1 : P.rem i = 1
        · -- then sum pay = 0, d i =1
          have ht := htot i
          have hsum0 : (∑ c, P.pay i c) = 0 := by linarith
          have hd1 : d i = 1 := by
            have h1le := hdle1 i
            have h1ge : (1 : ℚ) ≤ d i := by
              have h := hdrem i
              rw [h1] at h
              exact h
            linarith
          rw [hsum0, mul_zero, hd1]; norm_num
        · have hkey := hαeq i h1
          have ht := htot i
          -- α * sum = α * (1 - rem) = 1 - d
          have hseq : (∑ c, P.pay i c) = 1 - P.rem i := by linarith
          rw [hseq, hkey]
          ring
      · intro c hc
        apply Finset.sum_eq_zero
        intro i _
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun j => P.pay j c) (by intro j _; exact hpaynn j c)).mp (hlose c hc) i (Finset.mem_univ i)
        rw [hpay', h0, mul_zero]
    · -- Capped: α ≤ 1 scales down
      intro c hc
      have hcapped := hcap c hc
      refine le_trans ?_ hcapped
      apply Finset.sum_le_sum
      intro i _
      rw [hpay']
      have h1 : α i * P.pay i c ≤ 1 * P.pay i c :=
        mul_le_mul_of_nonneg_right (hαle1 i) (hpaynn i c)
      simpa using h1
    · -- pay' ≤ rem'
      intro i c
      rw [hpay', hrem']
      have hpayle : P.pay i c ≤ d i := by
        by_cases hcW : c ∈ W
        · have h1 : P.pay i c ≤ maxPay P W i := by
            unfold maxPay
            rw [Finset.le_fold_max]
            exact Or.inr ⟨c, hcW, le_refl _⟩
          exact le_trans h1 (le_max_right _ _)
        · -- pay = 0 by Supports clause 5 (sum over i)
          have hsum0 := hlose c hcW
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
            (f := fun j => P.pay j c) (by intro j _; exact hpaynn j c)).mp hsum0 i (Finset.mem_univ i)
          rw [h0]
          exact hdnn i
      calc α i * P.pay i c ≤ 1 * P.pay i c :=
            mul_le_mul_of_nonneg_right (hαle1 i) (hpaynn i c)
        _ = P.pay i c := one_mul _
        _ ≤ d i := hpayle
    · -- sum rem' = bpiPower < quota
      intro c hc
      have h := hpow c hc
      unfold bpiPower at h
      have heq : (∑ i ∈ approversIn E Finset.univ c, P'.rem i)
          = ∑ i ∈ approversIn E Finset.univ c, bpiPot P W i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hrem']
      rw [heq]
      exact h
  · -- Backward: same P, bpiPot = rem since pay ≤ rem
    rintro ⟨P, hsupp, hcap, hle, hrempow⟩
    refine ⟨P, hsupp, hcap, ?_⟩
    intro c hc
    have hpot : ∀ i, bpiPot P W i = P.rem i := by
      intro i
      unfold bpiPot
      apply max_eq_left
      unfold maxPay
      rw [Finset.fold_max_le]
      constructor
      · -- 0 ≤ rem ?
        obtain ⟨_, hremnn, _, _, _⟩ := hsupp
        exact hremnn i
      · intro c' _
        exact hle i c'
    have heq : (∑ i ∈ approversIn E Finset.univ c, bpiPot P W i)
        = ∑ i ∈ approversIn E Finset.univ c, P.rem i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hpot i]
    rw [show bpiPower E P W c = ∑ i ∈ approversIn E Finset.univ c, bpiPot P W i from rfl]
    rw [heq]
    exact hrempow c hc
