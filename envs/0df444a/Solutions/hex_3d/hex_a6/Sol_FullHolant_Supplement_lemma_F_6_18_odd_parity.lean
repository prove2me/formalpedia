-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_18_odd_parity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:18:43.448951+00:00
-- url     : https://prove2.me/submissions/baa6fd73-8765-4132-8e30-8951ad330114

import Mathlib

set_option autoImplicit false

theorem solution (N : ℕ) (hN : Odd N) (u v : Fin 4 → ℂ)
    (hP : ∀ k l : Fin 4, k ≠ l → ∃ α : ℂ, α ^ N = 1 ∧
      ((u l = -α * u k ∧ v k = -α * v l) ∨ (v l = 0 ∧ u l = 0 ∧ v k = α * u k) ∨
        (u k = 0 ∧ v k = 0 ∧ u l = α * v l)))
    (hR : ∀ i j : Fin 4, i ≠ j → ∃ α : ℂ, α ^ N = 1 ∧
      ((v i = -α * u j ∧ v j = -α * u i) ∨ (u i = 0 ∧ v i = 0 ∧ v j = α * u j) ∨
        (u j = 0 ∧ v j = 0 ∧ v i = α * u i))) :
    (∀ a, u a = 0 ↔ v a = 0) ∧
    (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ¬ (u a ≠ 0 ∧ u b ≠ 0 ∧ u c ≠ 0)) ∧
    (∀ k, u k ≠ 0 → ∃ δ : ℂ, δ ^ N = 1 ∧ v k = δ * u k) ∧
    (∀ k l, k ≠ l → u k ≠ 0 → u l ≠ 0 →
      ∃ γ : ℂ, γ ^ N = 1 ∧ u l = -γ * u k ∧ v k = -γ * v l) := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have ne0 : ∀ α : ℂ, α ^ N = 1 → α ≠ 0 := by
    intro α hα h0; rw [h0, zero_pow hN0] at hα; exact zero_ne_one hα
  have hnext : ∀ k : Fin 4, k ≠ k + 1 := by decide
  -- (a) each complementary pair is zero or has both entries nonzero
  have hA : ∀ a, u a = 0 ↔ v a = 0 := by
    intro k
    constructor
    · intro hu
      by_contra hv
      set l := k + 1
      obtain ⟨α, hα, h⟩ := hP l k (hnext k).symm
      have hul : u l = 0 ∧ v l ≠ 0 := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, -, -⟩ | ⟨-, -, h3⟩
        · rw [hu] at h1
          have : u l = 0 := by
            rcases mul_eq_zero.mp h1.symm with h | h
            · exact absurd (neg_eq_zero.mp h) (ne0 α hα)
            · exact h
          refine ⟨this, fun h0 => hv ?_⟩
          rw [h0] at h2
          rcases mul_eq_zero.mp h2.symm with h | h
          · exact absurd (neg_eq_zero.mp h) (ne0 α hα)
          · exact h
        · exact absurd h1 hv
        · rw [hu] at h3
          rcases mul_eq_zero.mp h3.symm with h | h
          · exact absurd h (ne0 α hα)
          · exact absurd h hv
      obtain ⟨β, hβ, h'⟩ := hR k l (hnext k)
      rcases h' with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · rw [hul.1, mul_zero] at h1; exact hv h1
      · exact hv h1
      · exact hul.2 h1
    · intro hv
      by_contra hu
      set l := k + 1
      obtain ⟨α, hα, h⟩ := hP k l (hnext k)
      have hvl : v l = 0 ∧ u l ≠ 0 := by
        rcases h with ⟨h1, h2⟩ | ⟨-, -, h3⟩ | ⟨h1, -, -⟩
        · rw [hv] at h2
          have : v l = 0 := by
            rcases mul_eq_zero.mp h2.symm with h | h
            · exact absurd (neg_eq_zero.mp h) (ne0 α hα)
            · exact h
          refine ⟨this, fun h0 => hu ?_⟩
          have := h1
          rw [h0] at this
          rcases mul_eq_zero.mp this.symm with h | h
          · exact absurd (neg_eq_zero.mp h) (ne0 α hα)
          · exact h
        · rw [hv] at h3
          rcases mul_eq_zero.mp h3.symm with h | h
          · exact absurd h (ne0 α hα)
          · exact absurd h hu
        · exact absurd h1 hu
      obtain ⟨β, hβ, h'⟩ := hR k l (hnext k)
      rcases h' with ⟨-, h1⟩ | ⟨h1, -, -⟩ | ⟨-, -, h1⟩
      · rw [hvl.1] at h1
        rcases mul_eq_zero.mp h1.symm with h | h
        · exact absurd (neg_eq_zero.mp h) (ne0 β hβ)
        · exact hu h
      · exact hu h1
      · rw [hv, zero_eq_mul] at h1
        rcases h1 with h | h
        · exact ne0 β hβ h
        · exact hu h
  -- the proportional alternative is forced when both u-entries are nonzero
  have prop : ∀ k l, k ≠ l → u k ≠ 0 → u l ≠ 0 →
      ∃ γ : ℂ, γ ^ N = 1 ∧ u l = -γ * u k ∧ v k = -γ * v l := by
    intro k l hkl hk hl
    obtain ⟨α, hα, h⟩ := hP k l hkl
    rcases h with h | ⟨-, h, -⟩ | ⟨h, -, -⟩
    · exact ⟨α, hα, h⟩
    · exact absurd h hl
    · exact absurd h hk
  refine ⟨hA, ?_, ?_, prop⟩
  · rintro a b c hab hac hbc ⟨ha, hb, hc⟩
    obtain ⟨α, hα, h1, -⟩ := prop a b hab ha hb
    obtain ⟨β, hβ, h2, -⟩ := prop b c hbc hb hc
    obtain ⟨γ, hγ, h3, -⟩ := prop a c hac ha hc
    have e : -γ = β * α := by
      apply mul_right_cancel₀ ha
      rw [← h3, h2, h1]; ring
    have : (-γ) ^ N = 1 := by rw [e, mul_pow, hα, hβ, one_mul]
    rw [neg_pow, hγ, hN.neg_one_pow] at this
    norm_num at this
  · intro k hk
    -- among the three other indices at least one carries a zero pair
    have hz : ∃ m, m ≠ k ∧ u m = 0 := by
      by_contra hall
      push Not at hall
      have key : ∀ k : Fin 4, ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          a ≠ k ∧ b ≠ k ∧ c ≠ k := by decide
      obtain ⟨a, b, c, hab, hac, hbc, hak, hbk, hck⟩ := key k
      have h3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ¬ (u a ≠ 0 ∧ u b ≠ 0 ∧ u c ≠ 0) := by
        rintro a b c hab hac hbc ⟨ha, hb, hc⟩
        obtain ⟨α, hα, h1, -⟩ := prop a b hab ha hb
        obtain ⟨β, hβ, h2, -⟩ := prop b c hbc hb hc
        obtain ⟨γ, hγ, h3, -⟩ := prop a c hac ha hc
        have e : -γ = β * α := by
          apply mul_right_cancel₀ ha
          rw [← h3, h2, h1]; ring
        have : (-γ) ^ N = 1 := by rw [e, mul_pow, hα, hβ, one_mul]
        rw [neg_pow, hγ, hN.neg_one_pow] at this
        norm_num at this
      exact h3 a b c hab hac hbc ⟨hall a hak, hall b hbk, hall c hck⟩
    obtain ⟨m, hmk, hm⟩ := hz
    have hvm : v m = 0 := (hA m).mp hm
    obtain ⟨α, hα, h⟩ := hP k m hmk.symm
    rcases h with ⟨h1, -⟩ | ⟨-, -, h3⟩ | ⟨h1, -, -⟩
    · rw [hm] at h1
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd (neg_eq_zero.mp h) (ne0 α hα)
      · exact absurd h hk
    · exact ⟨α, hα, h3⟩
    · exact absurd h1 hk
