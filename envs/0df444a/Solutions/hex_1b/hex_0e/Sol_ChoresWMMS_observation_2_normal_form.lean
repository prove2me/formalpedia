-- Prove2me | solution 1 for ChoresWMMS.observation_2_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:16:19.866393+00:00
-- url     : https://prove2.me/submissions/7a7e91ef-d030-4175-b3c8-0b3834efe2c4

import Theorems.hex_96.hex_fa.Thm_ChoresWMMS_property_2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ChoresWMMS
open Finset

namespace O2

variable {k : ℕ}

lemma itemGroup_of_isM2 {i : ℕ} (x : T4Item k) (h : T4.isM2 i x = true) :
    T4.itemGroup x = i := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp [T4.isM2, T4.itemGroup] at h ⊢
  omega

lemma itemGroup_le_of_inB {j : ℕ} (x : T4Item k) (h : T4.inB j x = true) :
    T4.itemGroup x ≤ j := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp [T4.inB, T4.itemGroup] at h ⊢ <;> omega

lemma inB_false_of_isM2 {j : ℕ} (x : T4Item k) (h : T4.isM2 j x = true) :
    T4.inB j x = false := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp [T4.isM2, T4.inB] at h ⊢
  omega

/-- Observation 2 at level `i`. -/
def Pi (k i : ℕ) (X : FractionalAllocation (T4Agent k) (T4Item k)) : Prop :=
  (∃ x : T4Item k, T4.isM2 (i + 1) x = true ∧
      ∃ a : T4Agent k, T4.agentGroup a = i + 1 ∧ 0 < X.f a x) →
    ∀ a' : T4Agent k, T4.agentGroup a' = i → ∀ x' : T4Item k, i + 1 < T4.itemGroup x' →
      X.f a' x' = 0

/-- The entries touched by exchanges at level `i`. -/
def zone (i : ℕ) (c : T4Agent k) (x : T4Item k) : Prop :=
  (T4.agentGroup c = i ∨ T4.agentGroup c = i + 1) ∧
    (i + 1 < T4.itemGroup x ∨ T4.isM2 (i + 1) x = true)

def ctype (i : ℕ) (p : T4Agent k × T4Item k) : Prop :=
  (T4.agentGroup p.1 = i ∧ i + 1 < T4.itemGroup p.2) ∨
    (T4.agentGroup p.1 = i + 1 ∧ T4.isM2 (i + 1) p.2 = true)

open Classical in
noncomputable def cnt (i : ℕ) (X : FractionalAllocation (T4Agent k) (T4Item k)) : ℕ :=
  (univ.filter (fun p : T4Agent k × T4Item k => ctype i p ∧ 0 < X.f p.1 p.2)).card

lemma level [NeZero k] (i : ℕ) (n : ℕ) :
    ∀ X : FractionalAllocation (T4Agent k) (T4Item k), cnt i X = n →
    ∃ X' : FractionalAllocation (T4Agent k) (T4Item k),
      (∀ c, fracCost (thm4Instance k) X' c ≤ fracCost (thm4Instance k) X c) ∧
      (∀ c x, X'.f c x ≠ X.f c x → zone i c x) ∧ Pi k i X' := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro X hn
  by_cases hP : Pi k i X
  · exact ⟨X, fun c => le_rfl, fun c x h => absurd rfl h, hP⟩
  · simp only [Pi] at hP
    push Not at hP
    obtain ⟨⟨x, hx, b, hb, hpos⟩, a', ha', x', hx', hne⟩ := hP
    have hpos' : 0 < X.f a' x' := lt_of_le_of_ne (X.nonneg _ _) (Ne.symm hne)
    obtain ⟨X1, hc1, hz1, hr1⟩ := property_2 k X i a' b ha' hb x' x hx' hx
    have hlt : cnt i X1 < cnt i X := by
      unfold cnt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · rcases hz1 with h | h
        · refine ⟨(a', x'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ha', hx'⟩, hpos'⟩, ?_⟩
          intro hm
          have := (Finset.mem_filter.mp hm).2.2
          simp only [h] at this
          exact lt_irrefl _ this
        · refine ⟨(b, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hb, hx⟩, hpos⟩, ?_⟩
          intro hm
          have := (Finset.mem_filter.mp hm).2.2
          simp only [h] at this
          exact lt_irrefl _ this
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨hp.1, ?_⟩
        by_cases hch : (p.1 ≠ a' ∧ p.1 ≠ b) ∨ (p.2 ≠ x' ∧ p.2 ≠ x)
        · rw [← hr1 p.1 p.2 hch]; exact hp.2
        · push Not at hch
          obtain ⟨h1, h2⟩ := hch
          obtain ⟨c, y⟩ := p
          dsimp only at h1 h2 hp ⊢
          unfold ctype at hp
          dsimp only at hp
          have hc : c = a' ∨ c = b := by
            by_cases h : c = a'
            · exact Or.inl h
            · exact Or.inr (h1 h)
          have hy : y = x' ∨ y = x := by
            by_cases h : y = x'
            · exact Or.inl h
            · exact Or.inr (h2 h)
          have hIx := itemGroup_of_isM2 x hx
          rcases hc with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hpos'
          · exfalso
            rcases hp.1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
              first | omega | (have := itemGroup_of_isM2 _ h'; omega)
          · exfalso
            rcases hp.1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
              first | omega | (have := itemGroup_of_isM2 _ h'; omega)
          · exact hpos
    obtain ⟨X2, hc2, hz2, hP2⟩ := IH (cnt i X1) (by omega) X1 rfl
    refine ⟨X2, fun c => (hc2 c).trans (hc1 c), ?_, hP2⟩
    intro c y hcy
    by_cases h21 : X2.f c y = X1.f c y
    · have h1 : X1.f c y ≠ X.f c y := by rw [← h21]; exact hcy
      by_contra hz
      apply h1
      apply hr1
      by_contra hn'
      push Not at hn'
      apply hz
      obtain ⟨h1', h2'⟩ := hn'
      refine ⟨?_, ?_⟩
      · by_cases h : c = a'
        · left; rw [h]; exact ha'
        · right; rw [h1' h]; exact hb
      · by_cases h : y = x'
        · left; rw [h]; exact hx'
        · right; rw [h2' h]; exact hx
    · exact hz2 c y h21

lemma Pi_preserve {i j : ℕ} (hji : j < i) (X X' : FractionalAllocation (T4Agent k) (T4Item k))
    (hz : ∀ c x, X'.f c x ≠ X.f c x → zone i c x) (hP : Pi k j X) : Pi k j X' := by
  have key : ∀ c x, ¬ zone i c x → X'.f c x = X.f c x := fun c x h => by
    by_contra h'; exact h (hz c x h')
  rintro ⟨x, hx, a, ha, hpos⟩ a' ha' x' hx'
  have hIx := itemGroup_of_isM2 x hx
  rw [key a' x' (by rintro ⟨h, _⟩; omega)]
  have hax : ¬ zone i a x := by
    rintro ⟨h, h' | h'⟩
    · omega
    · have := itemGroup_of_isM2 x h'; omega
  exact hP ⟨x, hx, a, ha, by rw [← key a x hax]; exact hpos⟩ a' ha' x' hx'

lemma not_zone_of_obs1 {i j : ℕ} (c : T4Agent k) (x : T4Item k) (hx : T4.inB (j + 1) x = true)
    (hc : j < T4.agentGroup c) : ¬ zone i c x := by
  have hle := itemGroup_le_of_inB x hx
  rintro ⟨h, h' | h'⟩
  · omega
  · have := itemGroup_of_isM2 x h'
    rcases h with h | h
    · omega
    · have hj : j = i := by omega
      subst hj
      rw [inB_false_of_isM2 x h'] at hx
      exact absurd hx (by simp)

theorem multi [NeZero k] (X : FractionalAllocation (T4Agent k) (T4Item k)) :
    ∀ m, m ≤ k - 1 → ∃ X' : FractionalAllocation (T4Agent k) (T4Item k),
      (∀ c, fracCost (thm4Instance k) X' c ≤ fracCost (thm4Instance k) X c) ∧
      (∀ c x, X'.f c x ≠ X.f c x → ∃ i, zone i c x) ∧ ∀ i, 1 ≤ i → i ≤ m → Pi k i X'
  | 0, _ => ⟨X, fun _ => le_rfl, fun c x h => absurd rfl h, fun i h1 h2 => by omega⟩
  | m + 1, hm => by
    obtain ⟨Y, hcY, hzY, hPY⟩ := multi X m (by omega)
    obtain ⟨Z, hcZ, hzZ, hPZ⟩ := level (m + 1) (cnt (m + 1) Y) Y rfl
    refine ⟨Z, fun c => (hcZ c).trans (hcY c), ?_, ?_⟩
    · intro c x h
      by_cases h' : Z.f c x = Y.f c x
      · exact hzY c x (by rw [← h']; exact h)
      · exact ⟨m + 1, hzZ c x h'⟩
    · intro i h1 h2
      rcases Nat.lt_or_ge i (m + 1) with hlt | hge
      · exact Pi_preserve hlt Y Z hzZ (hPY i h1 (by omega))
      · have : i = m + 1 := by omega
        subst this; exact hPZ

end O2

end ChoresWMMS

open ChoresWMMS in
theorem solution (k : ℕ) [NeZero k] (X : FractionalAllocation (T4Agent k) (T4Item k)) :
    ∃ X' : FractionalAllocation (T4Agent k) (T4Item k),
      (∀ a, fracCost (thm4Instance k) X' a ≤ fracCost (thm4Instance k) X a) ∧
      ((∀ i, 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.inB (i + 1) x = true →
          ∀ a : T4Agent k, i < T4.agentGroup a → X.f a x = 0) →
        (∀ i, 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.inB (i + 1) x = true →
          ∀ a : T4Agent k, i < T4.agentGroup a → X'.f a x = 0)) ∧
      (∀ i, 1 ≤ i → i ≤ k - 1 →
        (∃ x : T4Item k, T4.isM2 (i + 1) x = true ∧
          ∃ a : T4Agent k, T4.agentGroup a = i + 1 ∧ 0 < X'.f a x) →
        ∀ a' : T4Agent k, T4.agentGroup a' = i → ∀ x' : T4Item k, i + 1 < T4.itemGroup x' →
          X'.f a' x' = 0) := by
  obtain ⟨X', hc, hz, hP⟩ := O2.multi X (k - 1) le_rfl
  refine ⟨X', hc, ?_, fun i h1 h2 => hP i h1 h2⟩
  intro h1 i hi1 hi2 x hx a ha
  by_contra hne
  obtain ⟨j, hj⟩ := hz a x (by rw [h1 i hi1 hi2 x hx a ha]; exact hne)
  exact O2.not_zone_of_obs1 a x hx ha hj
