-- Prove2me | solution 1 for LocalDecodersFT.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:39:15.185592+00:00
-- url     : https://prove2.me/submissions/df7f8e67-83ed-4497-8aaa-e5786243c509

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

open LocalDecodersFT

private lemma tg_add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    toricGrowthOpp a c = toricGrowthOpp a b + toricGrowthOpp b c := by
  unfold toricGrowthOpp
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

private lemma tg_one (a : ℕ) : toricGrowthOpp a (a + 1) = if a % 3 ≤ 1 then 1 else 0 := by
  unfold toricGrowthOpp
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  split_ifs <;> simp

private lemma tg_two (a : ℕ) : 1 ≤ toricGrowthOpp a (a + 2) := by
  rw [tg_add a (a + 1) (a + 2) (by omega) (by omega), tg_one, show a + 2 = (a + 1) + 1 by ring,
    tg_one]
  split_ifs <;> omega

private lemma tg_three (a : ℕ) : toricGrowthOpp a (a + 3) = 2 := by
  rw [tg_add a (a + 2) (a + 3) (by omega) (by omega), tg_add a (a + 1) (a + 2) (by omega) (by omega),
    tg_one, show a + 2 = (a + 1) + 1 by ring, tg_one, show a + 1 + 1 + 1 = (a + 2) + 1 by ring,
    show a + 1 + 1 = a + 2 by ring, tg_one]
  split_ifs <;> omega

private lemma tg_lower (a : ℕ) : ∀ d : ℕ, 2 * d ≤ 3 * toricGrowthOpp a (a + d) + 3 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | _ | _ | d
    · simp
    · omega
    · show 2 * 2 ≤ 3 * toricGrowthOpp a (a + 2) + 3
      have := tg_two a; omega
    · have h := ih d (by omega)
      rw [tg_add a (a + d) (a + (d + 3)) (by omega) (by omega),
        show a + (d + 3) = (a + d) + 3 by ring, tg_three]
      omega

private def cpt (x : Z2) (ch : Chan) (a b : ℕ) : Z2 :=
  x + ((-1 : ℤ) ^ ch.i * (a : ℤ), (-1 : ℤ) ^ ch.j * (b : ℤ))

private lemma srcX_cpt (x : Z2) (ch : Chan) (a b : ℕ) :
    ch.srcX (cpt x ch (a + 1) b) = cpt x ch a b := by
  cases ch <;> simp [cpt, Chan.srcX, Chan.i, Chan.j, xhat, Prod.ext_iff] <;> push_cast <;> ring_nf

private lemma srcY_cpt (x : Z2) (ch : Chan) (a b : ℕ) :
    ch.srcY (cpt x ch a (b + 1)) = cpt x ch a b := by
  cases ch <;> simp [cpt, Chan.srcY, Chan.i, Chan.j, yhat, Prod.ext_iff] <;> push_cast <;> ring_nf

private lemma step_keep (R : ToricState) (clk : ℕ) (ch : Chan) (r : Z2)
    (hm : R.m ch r = true) (hsrc : R.m ch (ch.srcX r) = true ∨ R.m ch (ch.srcY r) = true) :
    (toricStepWith 3 clk R.s R).m ch r = true := by
  simp only [toricStepWith]
  split_ifs with h1 h2 h3
  · rfl
  · rw [hm] at h2; exact absurd h2 (by decide)
  · subst h3
    simp only [ToricState.toom, hm, Bool.true_and]
    rcases hsrc with h | h <;> simp [h]
  · simp only [ToricState.toom, hm, Bool.true_and]
    rcases hsrc with h | h <;> simp [h]

private lemma step_grow (R : ToricState) (clk : ℕ) (hclk : clk ≤ 1) (ch : Chan) (r : Z2)
    (hsrc : R.m ch (ch.srcX r) = true ∨ R.m ch (ch.srcY r) = true) :
    (toricStepWith 3 clk R.s R).m ch r = true := by
  by_cases hm : R.m ch r = true
  · exact step_keep R clk ch r hm hsrc
  · have hm' : R.m ch r = false := by simpa using hm
    simp only [toricStepWith]
    split_ifs with h1
    · rfl
    · have hc : decide (clk + 2 ≤ 3) = true := by simp; omega
      rw [hc, Bool.and_true]
      rcases hsrc with h | h <;> simp [h]

theorem solution :
    (∀ t t' : ℕ, t ≤ t' → 2 * ((t' : ℝ) - t) / 3 - 1 ≤ (toricGrowthOpp t t' : ℝ)) ∧
    ∀ (st : ToricState) (t0 : ℕ) (x : Z2) (t t' : ℕ) (ch : Chan), t0 ≤ t → t ≤ t' →
      (∀ τ, t ≤ τ → τ ≤ t' → (toricRunFrom 3 st t0 τ).m ch x = true) →
      ∀ τ, t ≤ τ → τ ≤ t' → ∀ a b : ℕ, a + b ≤ toricGrowthOpp t τ →
        (toricRunFrom 3 st t0 τ).m ch
          (x + ((-1 : ℤ) ^ ch.i * (a : ℤ), (-1 : ℤ) ^ ch.j * (b : ℤ))) = true := by
  refine ⟨?_, ?_⟩
  · intro t t' htt'
    obtain ⟨d, rfl⟩ : ∃ d, t' = t + d := ⟨t' - t, by omega⟩
    have h := tg_lower t d
    have h' : 2 * (d : ℝ) ≤ 3 * (toricGrowthOpp t (t + d) : ℝ) + 3 := by exact_mod_cast h
    push_cast
    linarith
  · intro st t0 x t t' ch ht0 htt' hx
    have key : ∀ d : ℕ, t + d ≤ t' → ∀ a b : ℕ, a + b ≤ toricGrowthOpp t (t + d) →
        (toricRunFrom 3 st t0 (t + d)).m ch (cpt x ch a b) = true := by
      intro d
      induction d with
      | zero =>
        intro _ a b hab
        have h0 : toricGrowthOpp t (t + 0) = 0 := by simp [toricGrowthOpp]
        rw [h0] at hab
        have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha hb
        have : cpt x ch 0 0 = x := by simp [cpt]
        rw [this]
        exact hx t le_rfl htt'
      | succ d ih =>
        intro hd a b hab
        have hsplit : toricGrowthOpp t (t + (d + 1)) =
            toricGrowthOpp t (t + d) + (if (t + d) % 3 ≤ 1 then 1 else 0) := by
          rw [← tg_one, ← tg_add t (t + d) (t + d + 1) (by omega) (by omega)]
          rfl
        have hrun : toricRunFrom 3 st t0 (t + (d + 1)) =
            toricStepWith 3 ((t + d) % 3) (toricRunFrom 3 st t0 (t + d)).s
              (toricRunFrom 3 st t0 (t + d)) := by
          show toricRunFrom 3 st t0 ((t + d) + 1) = _
          rw [toricRunFrom, if_neg (by omega)]
          rfl
        by_cases hab0 : a = 0 ∧ b = 0
        · obtain ⟨rfl, rfl⟩ := hab0
          have : cpt x ch 0 0 = x := by simp [cpt]
          rw [this]
          exact hx _ (by omega) hd
        · -- one of the two sources lies in the previous cone
          have hsrc : (toricRunFrom 3 st t0 (t + d)).m ch (ch.srcX (cpt x ch a b)) = true ∨
              (toricRunFrom 3 st t0 (t + d)).m ch (ch.srcY (cpt x ch a b)) = true := by
            rcases Nat.eq_zero_or_pos a with ha | ha
            · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
              right
              rw [srcY_cpt]
              apply ih (by omega)
              rw [hsplit] at hab
              split_ifs at hab <;> omega
            · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
              left
              rw [srcX_cpt]
              apply ih (by omega)
              rw [hsplit] at hab
              split_ifs at hab <;> omega
          rw [hrun]
          by_cases hprev : a + b ≤ toricGrowthOpp t (t + d)
          · exact step_keep _ _ ch _ (ih (by omega) a b hprev) hsrc
          · have hclk : (t + d) % 3 ≤ 1 := by
              by_contra hc
              rw [hsplit, if_neg hc] at hab
              omega
            exact step_grow _ _ hclk ch _ hsrc
    intro τ hτ1 hτ2 a b hab
    obtain ⟨d, rfl⟩ : ∃ d, τ = t + d := ⟨τ - t, by omega⟩
    exact key d hτ2 a b hab
