-- Prove2me | solution 1 for LocalDecodersFT.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:36:46.497994+00:00
-- url     : https://prove2.me/submissions/959f6b85-800c-4589-899a-ca7b6ce37672

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

open LocalDecodersFT

private lemma growth_add' (q a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    repGrowthOpp q a c = repGrowthOpp q a b + repGrowthOpp q b c := by
  unfold repGrowthOpp
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

private lemma growth_one' (q a : ℕ) :
    repGrowthOpp q a (a + 1) = if a % q = 0 then 1 else 0 := by
  unfold repGrowthOpp
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  split_ifs <;> simp

private lemma growth_two_le (q a : ℕ) (hq : 2 ≤ q) : repGrowthOpp q a (a + 2) ≤ 1 := by
  rw [growth_add' q a (a + 1) (a + 2) (by omega) (by omega), growth_one',
    show a + 2 = (a + 1) + 1 by ring, growth_one']
  by_cases h1 : a % q = 0
  · have h2 : (a + 1) % q = 1 := by
      rw [Nat.add_mod, h1, zero_add, Nat.mod_mod_of_dvd _ (dvd_refl q),
        Nat.mod_eq_of_lt (by omega : 1 < q)]
    rw [if_pos h1, if_neg (by omega)]
  · rw [if_neg h1]
    split_ifs <;> omega

private lemma growth_upper (q a : ℕ) (hq : 2 ≤ q) : ∀ d : ℕ, 2 * repGrowthOpp q a (a + d) ≤ d + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | _ | d
    · simp [repGrowthOpp]
    · rw [growth_one']; split_ifs <;> omega
    · have h := ih d (by omega)
      rw [growth_add' q a (a + d) (a + (d + 2)) (by omega) (by omega),
        show a + (d + 2) = (a + d) + 2 by ring]
      have := growth_two_le q (a + d) hq
      omega

theorem solution (q : ℕ) (hq : 2 ≤ q) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ (t0 : ℕ) (r : ℝ), 1 ≤ r → ∀ (x0 : ℤ) (st : RepState),
      (∀ t, t0 ≤ t → ∀ y, (repRunFrom q st t0 t).s y = 0) →
      (∀ y, st.m y = true → (|y - x0| : ℝ) ≤ r) →
      (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, (repRunFrom q st t0 t).m y = false) ∧
      ∀ t, t0 ≤ t → ∀ y, (repRunFrom q st t0 t).m y = true → (|y - x0| : ℝ) ≤ b * r := by
  refine ⟨6, by norm_num, ?_⟩
  intro t0 r hr x0 st hs hm
  have hrun0 : ∀ τ, τ ≤ t0 → repRunFrom q st t0 τ = st := by
    intro τ
    induction τ with
    | zero => intro _; rfl
    | succ τ ih => intro h; rw [repRunFrom, if_pos (by omega)]
  have hstep : ∀ d, repRunFrom q st t0 (t0 + (d + 1)) =
      repStep q (t0 + d) (repRunFrom q st t0 (t0 + d)) := by
    intro d
    show repRunFrom q st t0 ((t0 + d) + 1) = _
    rw [repRunFrom, if_neg (by omega)]
  have hmsg : ∀ d y, (repRunFrom q st t0 (t0 + (d + 1))).m y = true →
      (repRunFrom q st t0 (t0 + d)).m (y - 1) = true ∧
      ((repRunFrom q st t0 (t0 + d)).m y = true ∨ (t0 + d) % q = 0) := by
    intro d y h
    rw [hstep] at h
    simp only [repStep, decide_eq_true_eq] at h
    have hs0 : (repRunFrom q st t0 (t0 + d)).s y = 0 := hs _ (by omega) y
    have hs1 : (repRunFrom q st t0 (t0 + d)).s (y + 1) = 0 := hs _ (by omega) (y + 1)
    rcases h with h | h | h | h
    · rw [hs0] at h; exact absurd h (by decide)
    · exact absurd h.1 (by rw [hs1]; decide)
    · exact ⟨h.2.2.2, Or.inr h.2.2.1⟩
    · exact ⟨h.2.2, Or.inl h.2.1⟩
  have inv : ∀ d y, (repRunFrom q st t0 (t0 + d)).m y = true →
      (x0 : ℝ) - r + d ≤ y ∧ (y : ℝ) ≤ x0 + r + repGrowthOpp q t0 (t0 + d) := by
    intro d
    induction d with
    | zero =>
      intro y h
      rw [Nat.add_zero, hrun0 t0 le_rfl] at h
      have h' := hm y h
      rw [abs_le] at h'
      simp only [Nat.cast_zero, add_zero, Nat.add_zero]
      have h0 : repGrowthOpp q t0 t0 = 0 := by simp [repGrowthOpp]
      rw [h0, Nat.cast_zero, add_zero]
      constructor <;> linarith [h'.1, h'.2]
    | succ d ih =>
      intro y h
      obtain ⟨h1, h2⟩ := hmsg d y h
      have hN : repGrowthOpp q t0 (t0 + (d + 1)) =
          repGrowthOpp q t0 (t0 + d) + (if (t0 + d) % q = 0 then 1 else 0) := by
        rw [← growth_one', ← growth_add' q t0 (t0 + d) (t0 + d + 1) (by omega) (by omega)]
        rfl
      obtain ⟨l1, u1⟩ := ih (y - 1) h1
      push_cast at l1 u1 ⊢
      constructor
      · linarith
      · rw [hN]
        rcases h2 with h2 | h2
        · obtain ⟨l2, u2⟩ := ih y h2
          split_ifs <;> push_cast <;> linarith
        · rw [if_pos h2]; push_cast; linarith
  have key : ∀ d y, (repRunFrom q st t0 (t0 + d)).m y = true →
      (d : ℝ) ≤ 4 * r + 1 ∧ (|y - x0| : ℝ) ≤ 6 * r := by
    intro d y h
    obtain ⟨l, u⟩ := inv d y h
    have hN := growth_upper q t0 hq d
    have hN' : 2 * (repGrowthOpp q t0 (t0 + d) : ℝ) ≤ d + 1 := by exact_mod_cast hN
    have hd : (d : ℝ) ≤ 4 * r + 1 := by linarith
    refine ⟨hd, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  constructor
  · intro t ht y
    by_contra hcon
    have hmy : (repRunFrom q st t0 t).m y = true := by simpa using hcon
    have ht0 : t0 ≤ t := by
      have : (t0 : ℝ) ≤ t := by linarith
      exact_mod_cast this
    obtain ⟨d, rfl⟩ : ∃ d, t = t0 + d := ⟨t - t0, by omega⟩
    obtain ⟨hd, -⟩ := key d y hmy
    push_cast at ht
    linarith
  · intro t ht y hy
    obtain ⟨d, rfl⟩ : ∃ d, t = t0 + d := ⟨t - t0, by omega⟩
    exact (key d y hy).2
