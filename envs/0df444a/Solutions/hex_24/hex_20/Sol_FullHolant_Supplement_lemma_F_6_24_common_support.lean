-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_24_common_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:18:14.474872+00:00
-- url     : https://prove2.me/submissions/2eee9b87-8823-4cdd-9b19-a388f875a74d

import Mathlib

set_option autoImplicit false

namespace FullHolantF624C

theorem sub_union {G : Type} [AddCommGroup G] (U V W : AddSubgroup G)
    (hW : (W : Set G) ⊆ (U : Set G) ∪ (V : Set G)) : W ≤ U ∨ W ≤ V := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨a, haW, haU⟩ := Set.not_subset.1 h1
  obtain ⟨b, hbW, hbV⟩ := Set.not_subset.1 h2
  have haV : a ∈ V := by
    rcases hW haW with h | h
    · exact absurd h haU
    · exact h
  have hbU : b ∈ U := by
    rcases hW hbW with h | h
    · exact h
    · exact absurd h hbV
  rcases hW (W.add_mem haW hbW) with h | h
  · apply haU
    have := U.sub_mem h hbU
    simpa using this
  · apply hbV
    have := V.sub_mem h haV
    simpa using this

theorem pencil {Y : Type} (A B : Y → ℂ) (s t : ℂ) (hst : s ≠ t) (y : Y)
    (h1 : A y - s * B y = 0) (h2 : A y - t * B y = 0) : A y = 0 ∧ B y = 0 := by
  have hB : B y = 0 := by
    have : (s - t) * B y = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hst)
  refine ⟨?_, hB⟩
  rw [hB] at h1; simpa using h1

theorem eq_of_le_card {G : Type} [AddCommGroup G] [Finite G] (H K : AddSubgroup G) (h : H ≤ K)
    (hc : Nat.card H = Nat.card K) : H = K :=
  AddSubgroup.eq_of_le_of_card_ge h hc.symm.le

/-- Two nonzero members of the pencil, with a third phase available, have the same support. -/
theorem two_same {G : Type} [AddCommGroup G] [Finite G] (A B : G → ℂ) (s t r : ℂ)
    (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r) (k : ℕ) (Hs Ht : AddSubgroup G)
    (hHs : {y | A y - s * B y ≠ 0} = (Hs : Set G)) (hHt : {y | A y - t * B y ≠ 0} = (Ht : Set G))
    (cs : Nat.card Hs = k) (ct : Nat.card Ht = k)
    (hr : (∃ y, A y - r * B y ≠ 0) → ∃ H : AddSubgroup G,
      {y | A y - r * B y ≠ 0} = (H : Set G) ∧ Nat.card H = k) :
    {y | A y - s * B y ≠ 0} = {y | A y - t * B y ≠ 0} := by
  by_cases hz : ∀ y, A y - r * B y = 0
  · ext y
    simp only [Set.mem_setOf_eq]
    have hA : A y = r * B y := by linear_combination hz y
    rw [hA]
    have e1 : r * B y - s * B y = (r - s) * B y := by ring
    have e2 : r * B y - t * B y = (r - t) * B y := by ring
    rw [e1, e2]
    have h1 : r - s ≠ 0 := sub_ne_zero.2 (Ne.symm hsr)
    have h2 : r - t ≠ 0 := sub_ne_zero.2 (Ne.symm htr)
    constructor
    · intro h; exact mul_ne_zero h2 (right_ne_zero_of_mul h)
    · intro h; exact mul_ne_zero h1 (right_ne_zero_of_mul h)
  push Not at hz
  obtain ⟨Hr, hHr, cr⟩ := hr hz
  -- the third support lies in the union of the first two (Equation (F.28))
  have hsub : (Hr : Set G) ⊆ (Hs : Set G) ∪ (Ht : Set G) := by
    intro y hy
    rw [← hHr] at hy
    rw [← hHs, ← hHt]
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    obtain ⟨hA, hB⟩ := pencil A B s t hst y hc.1 hc.2
    exact hy (by rw [hA, hB]; ring)
  have key : ∀ (H₁ H₂ : AddSubgroup G) (a b : ℂ), a ≠ b → a ≠ r → b ≠ r →
      {y | A y - a * B y ≠ 0} = (H₁ : Set G) → {y | A y - b * B y ≠ 0} = (H₂ : Set G) →
      Nat.card H₁ = k → Nat.card H₂ = k → Hr = H₁ → H₁ = H₂ := by
    intro H₁ H₂ a b hab har hbr h1 h2 c1 c2 hR
    have hle : H₂ ≤ H₁ := by
      intro y hy
      by_contra hny
      have hy2 : y ∈ {y | A y - b * B y ≠ 0} := by rw [h2]; exact hy
      have ha0 : A y - a * B y = 0 := by
        by_contra hne
        exact hny (by rw [← SetLike.mem_coe, ← h1]; exact hne)
      have hr0 : A y - r * B y = 0 := by
        by_contra hne
        apply hny
        rw [← hR, ← SetLike.mem_coe, ← hHr]; exact hne
      obtain ⟨hA, hB⟩ := pencil A B a r har y ha0 hr0
      exact hy2 (by rw [hA, hB]; ring)
    exact (eq_of_le_card H₂ H₁ hle (by rw [c1, c2])).symm
  rcases sub_union Hs Ht Hr hsub with h | h
  · have hR : Hr = Hs := eq_of_le_card Hr Hs h (by rw [cr, cs])
    rw [hHs, hHt, key Hs Ht s t hst hsr htr hHs hHt cs ct hR]
  · have hR : Hr = Ht := eq_of_le_card Hr Ht h (by rw [cr, ct])
    rw [hHs, hHt, key Ht Hs t s (Ne.symm hst) htr hsr hHt hHs ct cs hR]

end FullHolantF624C

open FullHolantF624C in
theorem solution {G : Type} [AddCommGroup G] [Finite G] (A B : G → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃) (k : ℕ)
    (hsupp : ∀ s ∈ Φ, (∃ y, A y - s * B y ≠ 0) →
      ∃ H : AddSubgroup G, {y | A y - s * B y ≠ 0} = (H : Set G) ∧ Nat.card H = k) :
    (∀ s ∈ Φ, ∀ y, A y - s * B y = 0) ∨
    ((∀ s ∈ Φ, ∀ t ∈ Φ, s ≠ t → (∀ y, A y - s * B y = 0) → ∃ y, A y - t * B y ≠ 0) ∧
      ∃ H : AddSubgroup G, ∀ s ∈ Φ, (∃ y, A y - s * B y ≠ 0) →
        {y | A y - s * B y ≠ 0} = (H : Set G)) := by
  by_cases hall : ∀ s ∈ Φ, ∀ y, A y - s * B y = 0
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨s₀, hs₀, y₀, hy₀⟩ := hall
  refine ⟨?_, ?_⟩
  · intro s hs t _ hst hzs
    by_contra hzt
    push Not at hzt
    obtain ⟨hA, hB⟩ := pencil A B s t hst y₀ (hzs y₀) (hzt y₀)
    exact hy₀ (by rw [hA, hB]; ring)
  · obtain ⟨H, hH, cH⟩ := hsupp s₀ hs₀ ⟨y₀, hy₀⟩
    refine ⟨H, fun s hs hnz => ?_⟩
    by_cases hss : s = s₀
    · subst hss; exact hH
    obtain ⟨Hs, hHs, cs⟩ := hsupp s hs hnz
    -- a third phase distinct from `s` and `s₀`
    obtain ⟨r, hr, hrs, hrs₀⟩ : ∃ r ∈ Φ, s ≠ r ∧ s₀ ≠ r := by
      by_cases a1 : s ≠ s₁ ∧ s₀ ≠ s₁
      · exact ⟨s₁, h₁, a1⟩
      by_cases a2 : s ≠ s₂ ∧ s₀ ≠ s₂
      · exact ⟨s₂, h₂, a2⟩
      rw [not_and_or, not_not, not_not] at a1 a2
      refine ⟨s₃, h₃, ?_, ?_⟩
      · intro h; subst h
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
        · exact h13 a1.symm
        · exact h13 a1.symm
        · exact h23 a2.symm
        · exact h12 (a1.symm.trans a2)
      · intro h; subst h
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
        · exact h12 (a1.symm.trans a2)
        · exact h23 a2.symm
        · exact h13 a1.symm
        · exact h13 a1.symm
    rw [two_same A B s s₀ r hss hrs hrs₀ k Hs H hHs hH cs cH (hsupp r hr), hH]
