-- Prove2me | solution 1 for SunMinCut.Cactus.lemma_G_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:14:29.766156+00:00
-- url     : https://prove2.me/submissions/9d195141-4fb3-4acc-9133-68f221dd3ab4

import Mathlib
import Definitions.hex_2b.hex_bf.Def_SunMinCut_Cactus_CactusGraph
import Definitions.hex_72.hex_10.Def_SunMinCut_Cactus_Intervals

section
namespace SunMinCut.Dev.G1
open SunMinCut.Cactus

variable {k M : ℕ}

lemma h_mono_left (J : ObjGraph k M) (hJ : J.Valid) (i c j : ℕ) (hic : i ≤ c) :
    J.h i j ≤ J.h c j := by
  classical
  unfold ObjGraph.h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨by omega, hr.2⟩
  · intro r _ _; exact (hJ r).2.2

lemma h_mono_right (J : ObjGraph k M) (hJ : J.Valid) (i c j : ℕ) (hcj : c ≤ j) :
    J.h i j ≤ J.h i c := by
  classical
  unfold ObjGraph.h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, by omega⟩
  · intro r _ _; exact (hJ r).2.2

lemma key_total (J : ObjGraph k M) (a b : ℕ) (h : a ≠ b) : J.KeyLt a b ∨ J.KeyLt b a := by
  unfold ObjGraph.KeyLt
  rcases lt_trichotomy (J.d a) (J.d b) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

lemma keylt_trans (J : ObjGraph k M) {a b c : ℕ} (h1 : J.KeyLt a b) (h2 : J.KeyLt b c) :
    J.KeyLt a c := by
  unfold ObjGraph.KeyLt at *
  rcases h1 with h | ⟨h, h'⟩ <;> rcases h2 with h'' | ⟨h'', h'''⟩
  · exact Or.inl (h.trans h'')
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by omega⟩

lemma candidate_iff (J : ObjGraph k M) (a b : ℕ) :
    J.IsCandidate a b ↔ 1 ≤ a ∧ a < b ∧ b ≤ k ∧ ∀ c, a < c → c < b → (J.KeyLt a c ∧ J.KeyLt b c) := by
  constructor
  · rintro ⟨h1, h2, h3, (⟨hab, hc⟩ | ⟨hba, hc⟩)⟩
    · exact ⟨h1, h2, h3, fun c h4 h5 => ⟨keylt_trans J hab (hc c h4 h5), hc c h4 h5⟩⟩
    · exact ⟨h1, h2, h3, fun c h4 h5 => ⟨hc c h4 h5, keylt_trans J hba (hc c h4 h5)⟩⟩
  · rintro ⟨h1, h2, h3, hc⟩
    refine ⟨h1, h2, h3, ?_⟩
    rcases key_total J a b (by omega) with h | h
    · exact Or.inl ⟨h, fun c h4 h5 => (hc c h4 h5).2⟩
    · exact Or.inr ⟨h, fun c h4 h5 => (hc c h4 h5).1⟩

lemma keylt_irrefl (J : ObjGraph k M) (a : ℕ) : ¬ J.KeyLt a a := by
  unfold ObjGraph.KeyLt
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

/-- Candidate arcs never cross. -/
lemma no_cross (J : ObjGraph k M) {a b c d : ℕ} (h1 : J.IsCandidate a c) (h2 : J.IsCandidate b d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : False := by
  rw [candidate_iff] at h1 h2
  have x2 := (h1.2.2.2 b hab hbc).2
  have y1 := (h2.2.2.2 c hbc hcd).1
  exact keylt_irrefl J b (keylt_trans J y1 x2)

lemma min_pair (J : ObjGraph k M) (hJ : J.Valid) (hk : 2 ≤ k) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ k ∧ (∀ i' j', 1 ≤ i' → i' < j' → j' ≤ k → J.F i j ≤ J.F i' j') ∧
      ∀ c, i < c → c < j → J.d i < J.d c ∧ J.d j < J.d c := by
  classical
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p => p.1 < p.2
  have hP : P.Nonempty := ⟨(1, 2), by simp [P]; omega⟩
  obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image P (fun p => J.F p.1 p.2) hP
  let Q := P.filter fun p => J.F p.1 p.2 = J.F p0.1 p0.2
  have hQ : Q.Nonempty := ⟨p0, by simp [Q, hp0]⟩
  obtain ⟨p1, hp1, hmin1⟩ := Finset.exists_min_image Q (fun p => p.2 - p.1) hQ
  have hFmin : ∀ i' j', 1 ≤ i' → i' < j' → j' ≤ k → J.F p0.1 p0.2 ≤ J.F i' j' := fun i' j' a b c =>
    hmin (i', j') (by simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
                      exact ⟨⟨⟨a, by omega⟩, by omega, c⟩, b⟩)
  have hmin' : ∀ p : ℕ × ℕ, 1 ≤ p.1 → p.1 < p.2 → p.2 ≤ k → J.F p.1 p.2 = J.F p0.1 p0.2 →
      p1.2 - p1.1 ≤ p.2 - p.1 := fun p a b c d =>
    hmin1 p (by simp only [Q, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
                exact ⟨⟨⟨⟨a, by omega⟩, by omega, c⟩, b⟩, d⟩)
  simp only [Q, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1
  obtain ⟨⟨⟨⟨h1a, h1b⟩, h1c, h1d⟩, h1e⟩, h1F⟩ := hp1
  refine ⟨p1.1, p1.2, h1a, h1e, h1d, ?_, ?_⟩
  · intro i' j' hi' hij' hj'
    rw [h1F]
    exact hFmin i' j' hi' hij' hj'
  · intro c hc1 hc2
    constructor
    · by_contra hle
      push Not at hle
      have hF : J.F c p1.2 ≤ J.F p1.1 p1.2 := by
        unfold ObjGraph.F
        have := h_mono_left J hJ p1.1 c p1.2 hc1.le
        linarith
      have h2 : J.F c p1.2 = J.F p0.1 p0.2 := le_antisymm (h1F ▸ hF)
        (hFmin c p1.2 (by omega) hc2 h1d)
      have := hmin' (c, p1.2) (by simp only; omega) (by simpa using hc2) (by simpa using h1d) h2
      simp only at this; omega
    · by_contra hle
      push Not at hle
      have hF : J.F p1.1 c ≤ J.F p1.1 p1.2 := by
        unfold ObjGraph.F
        have := h_mono_right J hJ p1.1 c p1.2 hc2.le
        linarith
      have h2 : J.F p1.1 c = J.F p0.1 p0.2 := le_antisymm (h1F ▸ hF)
        (hFmin p1.1 c h1a hc1 (by omega))
      have := hmin' (p1.1, c) (by simpa using h1a) (by simpa using hc1) (by simp only; omega) h2
      simp only at this; omega

end SunMinCut.Dev.G1

namespace SunMinCut.Cactus
open SunMinCut.Dev.G1

theorem chk_lemma_G_1 (k M : ℕ) (J : ObjGraph k M) (hJ : J.Valid) (hk : 2 ≤ k) :
    (∃ a b, J.IsCandidate a b ∧ ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → J.F a b ≤ J.F i j) ∧
    ∀ a c b d : ℕ, J.IsCandidate a c → J.IsCandidate b d →
      Set.Ioo (a : ℝ) c ⊆ Set.Ioo (b : ℝ) d ∨ Set.Ioo (b : ℝ) d ⊆ Set.Ioo (a : ℝ) c ∨
        Disjoint (Set.Ioo (a : ℝ) c) (Set.Ioo (b : ℝ) d) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, j, h1, h2, h3, hmin, hbet⟩ := min_pair J hJ hk
    refine ⟨i, j, ?_, hmin⟩
    rw [candidate_iff]
    exact ⟨h1, h2, h3, fun c hc1 hc2 =>
      ⟨Or.inl (hbet c hc1 hc2).1, Or.inl (hbet c hc1 hc2).2⟩⟩
  · intro a c b d h1 h2
    have hac : a < c := h1.2.1
    have hbd : b < d := h2.2.1
    by_cases hd1 : c ≤ b
    · right; right
      rw [Set.disjoint_left]
      intro x hx hx'
      have : (c : ℝ) ≤ b := by exact_mod_cast hd1
      linarith [hx.2, hx'.1]
    by_cases hd2 : d ≤ a
    · right; right
      rw [Set.disjoint_left]
      intro x hx hx'
      have : (d : ℝ) ≤ a := by exact_mod_cast hd2
      linarith [hx.1, hx'.2]
    push Not at hd1 hd2
    rcases le_total b a with hba | hab
    · rcases le_total c d with hcd | hdc
      · left
        intro x hx
        exact ⟨lt_of_le_of_lt (by exact_mod_cast hba) hx.1,
          lt_of_lt_of_le hx.2 (by exact_mod_cast hcd)⟩
      · rcases Nat.eq_or_lt_of_le hba with e1 | e1
        · right; left
          intro x hx
          subst e1
          exact ⟨hx.1, lt_of_lt_of_le hx.2 (by exact_mod_cast hdc)⟩
        · rcases Nat.eq_or_lt_of_le hdc with e2 | e2
          · left
            intro x hx
            subst e2
            exact ⟨lt_trans (by exact_mod_cast e1) hx.1, hx.2⟩
          · exact (no_cross J h2 h1 e1 hd2 e2).elim
    · rcases le_total d c with hdc | hcd
      · right; left
        intro x hx
        exact ⟨lt_of_le_of_lt (by exact_mod_cast hab) hx.1,
          lt_of_lt_of_le hx.2 (by exact_mod_cast hdc)⟩
      · rcases Nat.eq_or_lt_of_le hab with e1 | e1
        · left
          intro x hx
          subst e1
          exact ⟨hx.1, lt_of_lt_of_le hx.2 (by exact_mod_cast hcd)⟩
        · rcases Nat.eq_or_lt_of_le hcd with e2 | e2
          · right; left
            intro x hx
            subst e2
            exact ⟨lt_trans (by exact_mod_cast e1) hx.1, hx.2⟩
          · exact (no_cross J h1 h2 e1 hd1 e2).elim

end SunMinCut.Cactus
end

open SunMinCut.Cactus in
theorem solution : type_of% @SunMinCut.Cactus.chk_lemma_G_1 := @SunMinCut.Cactus.chk_lemma_G_1
