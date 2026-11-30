-- Prove2me | solution 1 for FoundationsML.MultiClass.branching_program_index_net_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:38:22.99839+00:00
-- url     : https://prove2.me/submissions/eb91447c-a09a-4d00-ae27-8fd4b66d6199

import Mathlib

open Set

namespace MM4Aux

lemma log_one_add_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : 2 * ε / 3 ≤ Real.log (1 + ε) := by
  have hx0 : 0 < 2 * ε / 3 := by positivity
  have hx1 : 2 * ε / 3 < 1 := by linarith
  have h := Real.exp_bound_div_one_sub_of_interval' hx0 hx1
  have h2 : 1 / (1 - 2 * ε / 3) ≤ 1 + ε := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

end MM4Aux

open MM4Aux

theorem solution (I : ℝ → ℝ) (hcont : ContinuousOn I (Icc 0 1)) (hI0 : I 0 = 0) (hI1 : I 1 = 0)
    (hlow : ∀ q ∈ Icc (0 : ℝ) 1, min q (1 - q) ≤ I q) (hup : ∀ q ∈ Icc (0 : ℝ) 1, I q ≤ 1)
    (hmono : MonotoneOn I (Icc 0 (1 / 2))) (hanti : AntitoneOn I (Icc (1 / 2) 1))
    (θ ε : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (w : ℕ) (u : ℕ → ℝ), u 0 = 0 ∧ u w = 1 ∧ (∀ i < w, u i < u (i + 1)) ∧
      (∀ i, 0 < i → i ≤ w → ∀ q ∈ Icc (u (i - 1)) (u i), ∀ x ∈ Icc (u (i - 1)) (u i),
        I x ≤ max θ ((1 + ε) * I q)) ∧
      (w : ℝ) ≤ 4 + 3 * Real.log (1 / θ) / ε := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hIh : 1 / 2 ≤ I (1 / 2) := by have := hlow _ hhalf; norm_num at this ⊢; linarith
  have hIh1 : I (1 / 2) ≤ 1 := hup _ hhalf
  set c : ℕ → ℝ := fun k => I (1 / 2) / (1 + ε) ^ k with hc
  have hcpos : ∀ k, 0 < c k := fun k => div_pos (by linarith) (pow_pos (by linarith) _)
  have hcle : ∀ k, c k ≤ I (1 / 2) := fun k =>
    div_le_self (by linarith) (one_le_pow₀ (by linarith))
  have hcsucc : ∀ k, c k = (1 + ε) * c (k + 1) := by
    intro k; simp only [hc, pow_succ]; field_simp
  -- preimages on both halves
  have hA : ∀ k, ∃ a ∈ Icc (0 : ℝ) (1 / 2), I a = c k := by
    intro k
    have hsub := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hcont.mono (Icc_subset_Icc le_rfl (by norm_num)))
    obtain ⟨a, ha, hfa⟩ := hsub ⟨by rw [hI0]; exact (hcpos k).le, hcle k⟩
    exact ⟨a, ha, hfa⟩
  have hB : ∀ k, ∃ b ∈ Icc (1 / 2 : ℝ) 1, I b = c k := by
    intro k
    have hsub := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl))
    obtain ⟨b, hb, hfb⟩ := hsub ⟨by rw [hI1]; exact (hcpos k).le, hcle k⟩
    exact ⟨b, hb, hfb⟩
  choose a0 ha0 hIa0 using hA
  choose b0 hb0 hIb0 using hB
  set a : ℕ → ℝ := fun k => if k = 0 then 1 / 2 else a0 k with ha
  set b : ℕ → ℝ := fun k => if k = 0 then 1 / 2 else b0 k with hb
  have haI : ∀ k, a k ∈ Icc (0 : ℝ) (1 / 2) ∧ I (a k) = c k := by
    intro k; by_cases hk : k = 0
    · subst hk; simp only [ha, if_pos]; exact ⟨⟨by norm_num, le_rfl⟩, by simp [hc]⟩
    · simp only [ha, if_neg hk]; exact ⟨ha0 k, hIa0 k⟩
  have hbI : ∀ k, b k ∈ Icc (1 / 2 : ℝ) 1 ∧ I (b k) = c k := by
    intro k; by_cases hk : k = 0
    · subst hk; simp only [hb, if_pos]; exact ⟨⟨le_rfl, by norm_num⟩, by simp [hc]⟩
    · simp only [hb, if_neg hk]; exact ⟨hb0 k, hIb0 k⟩
  -- strict monotonicity of the preimages
  have hclt : ∀ k, c (k + 1) < c k := by
    intro k; rw [hcsucc k]; have := hcpos (k + 1); nlinarith
  have hastep : ∀ k, a (k + 1) < a k := by
    intro k
    by_contra hcon; push_neg at hcon
    have := hmono (haI k).1 (haI (k + 1)).1 hcon
    rw [(haI k).2, (haI (k + 1)).2] at this
    linarith [hclt k]
  have hbstep : ∀ k, b k < b (k + 1) := by
    intro k
    by_contra hcon; push_neg at hcon
    have := hanti (hbI (k + 1)).1 (hbI k).1 hcon
    rw [(hbI k).2, (hbI (k + 1)).2] at this
    linarith [hclt k]
  -- the number of geometric levels
  set L := Real.log (1 / θ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hθ0]; linarith)
  have hlog := log_one_add_ge hε0 hε1
  have hlogpos : 0 < Real.log (1 + ε) := lt_of_lt_of_le (by positivity) hlog
  set K : ℕ := ⌈L / Real.log (1 + ε)⌉₊ with hK
  have hKge : L / Real.log (1 + ε) ≤ K := Nat.le_ceil _
  have hKlt : (K : ℝ) < L / Real.log (1 + ε) + 1 := Nat.ceil_lt_add_one (div_nonneg hL0 hlogpos.le)
  have hcK : c K ≤ θ := by
    have h1 : L ≤ K * Real.log (1 + ε) := by rwa [div_le_iff₀ hlogpos] at hKge
    have h2 : 1 / θ ≤ (1 + ε) ^ K := by
      rw [← Real.exp_log (by positivity : 0 < 1 / θ), ← Real.exp_log (pow_pos (by linarith : (0:ℝ) < 1 + ε) K),
        Real.log_pow]
      exact Real.exp_le_exp.2 h1
    simp only [hc]
    rw [div_le_iff₀ (pow_pos (by linarith) _)]
    have : 1 ≤ θ * (1 + ε) ^ K := by rwa [div_le_iff₀ hθ0, mul_comm] at h2
    linarith
  have hapos : 0 < a K := by
    rcases (haI K).1.1.eq_or_lt with h | h
    · have := (haI K).2; rw [← h, hI0] at this; linarith [hcpos K]
    · exact h
  have hblt : b K < 1 := by
    rcases (hbI K).1.2.eq_or_lt with h | h
    · have := (hbI K).2; rw [h, hI1] at this; linarith [hcpos K]
    · exact h
  -- the net
  set u : ℕ → ℝ := fun i => if i = 0 then 0 else if i ≤ K + 1 then a (K + 1 - i)
    else if i ≤ 2 * K + 1 then b (i - K - 1) else 1 with hu
  refine ⟨2 * K + 2, u, by simp [hu], ?_, ?_, ?_, ?_⟩
  · simp only [hu]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro i hi
    by_cases h0 : i = 0
    · subst h0; simp only [hu, if_pos, zero_add, if_neg one_ne_zero, if_pos (by omega : 1 ≤ K + 1)]
      simpa using hapos
    by_cases h1 : i ≤ K
    · simp only [hu, if_neg h0, if_pos (by omega : i ≤ K + 1), if_neg (by omega : i + 1 ≠ 0),
        if_pos (by omega : i + 1 ≤ K + 1)]
      have := hastep (K - i)
      rwa [show K - i + 1 = K + 1 - i by omega, show K - i = K + 1 - (i + 1) by omega] at this
    by_cases h2 : i ≤ 2 * K
    · have hb' : u i = b (i - K - 1) := by
        simp only [hu, if_neg h0]
        by_cases h3 : i ≤ K + 1
        · rw [if_pos h3, show K + 1 - i = 0 by omega, show i - K - 1 = 0 by omega]; simp [ha, hb]
        · rw [if_neg h3, if_pos (by omega)]
      have hb'' : u (i + 1) = b (i - K - 1 + 1) := by
        simp only [hu, if_neg (by omega : i + 1 ≠ 0), if_neg (by omega : ¬ i + 1 ≤ K + 1),
          if_pos (by omega : i + 1 ≤ 2 * K + 1)]
        congr 1; omega
      rw [hb', hb'']; exact hbstep _
    · have hi' : i = 2 * K + 1 := by omega
      subst hi'
      have e1 : u (2 * K + 1) = b K := by
        simp only [hu, if_neg (by omega : 2 * K + 1 ≠ 0)]
        by_cases h3 : 2 * K + 1 ≤ K + 1
        · have hK0 : K = 0 := by omega
          rw [if_pos h3]; simp [hK0, ha, hb]
        · rw [if_neg h3, if_pos le_rfl]; congr 1; omega
      have e2 : u (2 * K + 1 + 1) = 1 := by
        simp only [hu]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [e1, e2]; exact hblt
  · intro i hi0 hiw q hq x hx
    -- bounds from monotonicity on the two halves
    have hleft : ∀ k, x ∈ Icc (a (k + 1)) (a k) → q ∈ Icc (a (k + 1)) (a k) →
        I x ≤ (1 + ε) * I q := by
      intro k hxk hqk
      have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨(haI (k + 1)).1.1.trans hxk.1, hxk.2.trans (haI k).1.2⟩
      have hq' : q ∈ Icc (0 : ℝ) (1 / 2) := ⟨(haI (k + 1)).1.1.trans hqk.1, hqk.2.trans (haI k).1.2⟩
      have h1 : I x ≤ c k := (haI k).2 ▸ hmono hx' (haI k).1 hxk.2
      have h2 : c (k + 1) ≤ I q := (haI (k + 1)).2 ▸ hmono (haI (k + 1)).1 hq' hqk.1
      rw [hcsucc k] at h1; nlinarith
    have hright : ∀ k, x ∈ Icc (b k) (b (k + 1)) → q ∈ Icc (b k) (b (k + 1)) →
        I x ≤ (1 + ε) * I q := by
      intro k hxk hqk
      have hx' : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨(hbI k).1.1.trans hxk.1, hxk.2.trans (hbI (k + 1)).1.2⟩
      have hq' : q ∈ Icc (1 / 2 : ℝ) 1 := ⟨(hbI k).1.1.trans hqk.1, hqk.2.trans (hbI (k + 1)).1.2⟩
      have h1 : I x ≤ c k := (hbI k).2 ▸ hanti (hbI k).1 hx' hxk.1
      have h2 : c (k + 1) ≤ I q := (hbI (k + 1)).2 ▸ hanti hq' (hbI (k + 1)).1 hqk.2
      rw [hcsucc k] at h1; nlinarith
    by_cases h1 : i = 1
    · subst h1
      have e0 : u (1 - 1) = 0 := by simp [hu]
      have e1 : u 1 = a K := by simp only [hu]; rw [if_neg one_ne_zero, if_pos (by omega)]; rfl
      rw [e0, e1] at hx
      have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx.1, hx.2.trans (haI K).1.2⟩
      have : I x ≤ c K := (haI K).2 ▸ hmono hx' (haI K).1 hx.2
      exact le_max_of_le_left (this.trans hcK)
    by_cases h2 : i ≤ K + 1
    · have e0 : u (i - 1) = a (K + 1 - (i - 1)) := by
        simp only [hu]; rw [if_neg (by omega), if_pos (by omega)]
      have e1 : u i = a (K + 1 - i) := by simp only [hu]; rw [if_neg (by omega), if_pos h2]
      rw [e0, e1, show K + 1 - (i - 1) = K + 1 - i + 1 by omega] at hx hq
      exact le_max_of_le_right (hleft _ hx hq)
    by_cases h3 : i ≤ 2 * K + 1
    · have e0 : u (i - 1) = b (i - K - 2) := by
        simp only [hu, if_neg (by omega : i - 1 ≠ 0)]
        by_cases h4 : i - 1 ≤ K + 1
        · rw [if_pos h4, show K + 1 - (i - 1) = 0 by omega, show i - K - 2 = 0 by omega]; simp [ha, hb]
        · rw [if_neg h4, if_pos (by omega)]; congr 1; omega
      have e1 : u i = b (i - K - 2 + 1) := by
        simp only [hu]; rw [if_neg (by omega), if_neg h2, if_pos h3]; congr 1; omega
      rw [e0, e1] at hx hq
      exact le_max_of_le_right (hright _ hx hq)
    · have hi' : i = 2 * K + 2 := by omega
      subst hi'
      have e0 : u (2 * K + 2 - 1) = b K := by
        simp only [hu, if_neg (by omega : 2 * K + 2 - 1 ≠ 0)]
        by_cases h4 : 2 * K + 2 - 1 ≤ K + 1
        · have hK0 : K = 0 := by omega
          rw [if_pos h4]; simp [hK0, ha, hb]
        · rw [if_neg h4, if_pos (by omega)]; congr 1; omega
      have e1 : u (2 * K + 2) = 1 := by
        simp only [hu]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [e0, e1] at hx
      have hx' : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨(hbI K).1.1.trans hx.1, hx.2⟩
      have : I x ≤ c K := (hbI K).2 ▸ hanti (hbI K).1 hx' hx.1
      exact le_max_of_le_left (this.trans hcK)
  · -- size bound
    have h1 : L / Real.log (1 + ε) ≤ 3 * L / (2 * ε) := by
      rw [div_le_div_iff₀ hlogpos (by positivity)]
      nlinarith
    have h2 : (3 * L / (2 * ε)) = 3 * L / ε / 2 := by field_simp
    push_cast
    nlinarith
