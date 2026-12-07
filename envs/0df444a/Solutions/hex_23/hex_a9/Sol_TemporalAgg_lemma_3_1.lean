-- Prove2me | solution 1 for TemporalAgg.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:59:39.590557+00:00
-- url     : https://prove2.me/submissions/8f5097ff-e8da-4e5f-ad73-82aaa9d7fe72

import Mathlib
import Definitions.hex_dc.hex_3b.Def_TemporalAgg_IsGTARun

open TemporalAgg

theorem temporalAgg_lemma_3_1_chain (g : ℕ → ℕ) (S : Finset ℕ) :
    S.Nonempty → (∀ x ∈ S, 1 ≤ g x) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * g x < g y ∨ 2 * g y < g x) →
    ∃ x ∈ S, 2 ^ (S.card - 1) ≤ g x := by
  induction S using Finset.induction_on_max_value g with
  | empty => intro h; simp at h
  | insert a s ha hmax ih =>
    intro _ hpos hpair
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, by simp, ?_⟩
      simpa using hpos a (by simp)
    · obtain ⟨x, hx, hxg⟩ := ih hs (fun y hy => hpos y (by simp [hy]))
        (fun y hy z hz => hpair y (by simp [hy]) z (by simp [hz]))
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      have hga : 1 ≤ g a := hpos a (by simp)
      have hlt : 2 * g x < g a := by
        rcases hpair x (by simp [hx]) a (by simp) hxa with h | h
        · exact h
        · have := hmax x hx; omega
      refine ⟨a, by simp, ?_⟩
      rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      have hc : s.card = (s.card - 1) + 1 := by
        have := hs.card_pos; omega
      rw [hc, pow_succ]
      omega

theorem solution {n : ℕ} (A : ℕ → Finset (Fin n)) (last : ℕ → Fin n → ℕ) (alg : ℕ → ℕ)
    (hrun : IsGTARun A last alg) (t : ℕ) :
    ((Finset.univ.image (last t)).card : ℝ) ≤ Real.logb 2 n + 1 := by
  set S := Finset.univ.image (last t) with hS
  have hlog : 0 ≤ Real.logb 2 n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simp; linarith
  have hpos : ∀ x ∈ S, 1 ≤ groupSize (last t) x := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
    unfold groupSize
    exact Finset.card_pos.mpr ⟨u, by simp⟩
  have hle : ∀ x, groupSize (last t) x ≤ n := by
    intro x
    unfold groupSize
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  rcases Nat.eq_zero_or_pos t with ht | ht
  · have hc : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
      rw [ht, hrun.1]
    have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  · have hstab : Stable (last t) := by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact (hrun.2 s).2
    have hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        2 * groupSize (last t) x < groupSize (last t) y ∨
          2 * groupSize (last t) y < groupSize (last t) x := by
      intro x hx y hy hxy
      have := hpos x hx; have := hpos y hy
      by_contra h
      push Not at h
      apply hstab x y
      exact ⟨hxy, by omega, by omega, by omega, by omega⟩
    obtain ⟨x, -, hx⟩ := temporalAgg_lemma_3_1_chain _ S hne hpos hpair
    have h2 : 2 ^ (S.card - 1) ≤ n := hx.trans (hle x)
    have hn : (0 : ℝ) < n := by
      have : 0 < n := lt_of_lt_of_le (Nat.one_le_two_pow) h2
      exact_mod_cast this
    have key : ((S.card - 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn, Real.rpow_natCast]
      exact_mod_cast h2
    have hc1 : 1 ≤ S.card := hne.card_pos
    push_cast [hc1] at key
    linarith
