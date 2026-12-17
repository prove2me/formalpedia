-- Prove2me | solution 1 for LocalDecodersFT.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:17:51.121464+00:00
-- url     : https://prove2.me/submissions/dee08f69-a987-474c-b7b3-efc99edb2b34

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

open LocalDecodersFT

private lemma growth_add (q a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    repGrowthOpp q a c = repGrowthOpp q a b + repGrowthOpp q b c := by
  unfold repGrowthOpp
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

private lemma growth_one (q a : ℕ) :
    repGrowthOpp q a (a + 1) = if a % q = 0 then 1 else 0 := by
  unfold repGrowthOpp
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  split_ifs <;> simp

private lemma growth_window (q m : ℕ) (hq : 0 < q) : 1 ≤ repGrowthOpp q m (m + q) := by
  unfold repGrowthOpp
  apply Finset.card_pos.mpr
  refine ⟨(m + q - 1) / q * q, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left _ _⟩
  · have h1 := Nat.div_add_mod (m + q - 1) q
    have h2 := Nat.mod_lt (m + q - 1) hq
    rw [mul_comm] at h1
    omega
  · have := Nat.div_mul_le_self (m + q - 1) q
    omega

private lemma growth_mul (q t : ℕ) (hq : 0 < q) : ∀ k : ℕ, k ≤ repGrowthOpp q t (t + k * q) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [growth_add q t (t + k * q) (t + (k + 1) * q) (by omega) (by nlinarith)]
    have h := growth_window q (t + k * q) hq
    rw [show t + k * q + q = t + (k + 1) * q by ring] at h
    omega

theorem solution (q : ℕ) (hq : 2 ≤ q) :
    (∀ t t' : ℕ, t ≤ t' → ((t' : ℝ) - t) / q - 1 ≤ (repGrowthOpp q t t' : ℝ)) ∧
    ∀ (st : RepState) (t0 : ℕ) (x : ℤ) (t t' : ℕ), t0 ≤ t → t ≤ t' →
      (∀ τ, t ≤ τ → τ ≤ t' → (repRunFrom q st t0 τ).m x = true) →
      ∀ τ, t ≤ τ → τ ≤ t' → ∀ i : ℕ, i ≤ repGrowthOpp q t τ →
        (repRunFrom q st t0 τ).m (x + i) = true := by
  have hq0 : 0 < q := by omega
  refine ⟨?_, ?_⟩
  · intro t t' htt'
    set k := (t' - t) / q with hk
    have hkq : k * q ≤ t' - t := Nat.div_mul_le_self _ _
    have hlt : t' - t < k * q + q := Nat.lt_div_mul_add hq0
    have h1 : k ≤ repGrowthOpp q t t' := by
      have := growth_mul q t hq0 k
      have h2 := growth_add q t (t + k * q) t' (by omega) (by omega)
      omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hreal : ((t' : ℝ) - t) < (k + 1) * q := by
      have : ((t' - t : ℕ) : ℝ) < ((k * q + q : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast [Nat.cast_sub htt'] at this
      linarith
    have : ((t' : ℝ) - t) / q < k + 1 := by
      rw [div_lt_iff₀ hqr]; exact hreal
    have h1' : (k : ℝ) ≤ repGrowthOpp q t t' := by exact_mod_cast h1
    linarith
  · intro st t0 x t t' ht0 htt' hx
    have key : ∀ d : ℕ, t + d ≤ t' → ∀ i : ℕ, i ≤ repGrowthOpp q t (t + d) →
        (repRunFrom q st t0 (t + d)).m (x + i) = true := by
      intro d
      induction d with
      | zero =>
        intro _ i hi
        have h0 : repGrowthOpp q t (t + 0) = 0 := by simp [repGrowthOpp]
        rw [h0] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hx t le_rfl htt'
      | succ d ih =>
        intro hd i hi
        have hsplit : repGrowthOpp q t (t + (d + 1)) =
            repGrowthOpp q t (t + d) + (if (t + d) % q = 0 then 1 else 0) := by
          rw [← growth_one, ← growth_add q t (t + d) (t + d + 1) (by omega) (by omega)]
          rfl
        have hrun : repRunFrom q st t0 (t + (d + 1)) =
            repStep q (t + d) (repRunFrom q st t0 (t + d)) := by
          show repRunFrom q st t0 ((t + d) + 1) = _
          rw [repRunFrom, if_neg (by omega)]
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · simpa using hx (t + (d + 1)) (by omega) hd
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          have hj : j ≤ repGrowthOpp q t (t + d) := by
            rw [hsplit] at hi
            split_ifs at hi <;> omega
          have hprev : (repRunFrom q st t0 (t + d)).m (x + j) = true := ih (by omega) j hj
          rw [hrun]
          set R := repRunFrom q st t0 (t + d) with hR
          have hy1 : x + ((j + 1 : ℕ) : ℤ) - 1 = x + (j : ℤ) := by push_cast; ring
          simp only [repStep, decide_eq_true_eq]
          by_cases hs : R.s (x + ((j + 1 : ℕ) : ℤ)) = 1
          · exact Or.inl hs
          · have hs0 : R.s (x + ((j + 1 : ℕ) : ℤ)) = 0 := by
              have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
              rcases h2 (R.s (x + ((j + 1 : ℕ) : ℤ))) with h | h
              · exact h
              · exact absurd h hs
            right; right
            by_cases hm : R.m (x + ((j + 1 : ℕ) : ℤ)) = true
            · right; exact ⟨hs0, hm, by rw [hy1]; exact hprev⟩
            · left
              refine ⟨hs0, by simpa using hm, ?_, by rw [hy1]; exact hprev⟩
              by_contra hc
              have hle : j + 1 ≤ repGrowthOpp q t (t + d) := by
                rw [hsplit, if_neg hc] at hi; simpa using hi
              exact hm (ih (by omega) (j + 1) hle)
    intro τ hτ1 hτ2 i hi
    obtain ⟨d, rfl⟩ : ∃ d, τ = t + d := ⟨τ - t, by omega⟩
    exact key d hτ2 i hi
