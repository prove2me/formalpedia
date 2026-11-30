-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:34.89469+00:00
-- url     : https://prove2.me/submissions/41884ecc-3d56-4911-b6fd-b3fbf81c9d01

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
open MultiplierAssoc206.Resolution
namespace SUBAux
variable {α β : Type}
theorem deriv_append (Φ : CNF α) (l : List (Clause α)) (c : Clause α) :
    IsDerivation Φ (l ++ [c]) ↔ IsDerivation Φ l ∧
      (c ∈ Φ ∨ ∃ a ∈ l, ∃ b ∈ l, IsResolvent a b c) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k hk
      have hk' : k < (l ++ [c]).length := by simp; omega
      rcases h k hk' with h1 | ⟨i, j, hi, hj, hr⟩
      · left; simpa [List.getElem_append_left hk] using h1
      · right
        refine ⟨i, j, hi, hj, ?_⟩
        simpa [List.getElem_append_left hk, List.getElem_append_left (lt_trans hi hk),
          List.getElem_append_left (lt_trans hj hk)] using hr
    · have hk' : l.length < (l ++ [c]).length := by simp
      rcases h l.length hk' with h1 | ⟨i, j, hi, hj, hr⟩
      · left; simpa using h1
      · right
        refine ⟨l[i], List.getElem_mem _, l[j], List.getElem_mem _, ?_⟩
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hr
  · rintro ⟨h, hc⟩ k hk
    simp at hk
    rcases Nat.lt_or_ge k l.length with hkl | hkl
    · rcases h k hkl with h1 | ⟨i, j, hi, hj, hr⟩
      · left; simpa [List.getElem_append_left hkl] using h1
      · right
        refine ⟨i, j, hi, hj, ?_⟩
        simpa [List.getElem_append_left hkl, List.getElem_append_left (lt_trans hi hkl),
          List.getElem_append_left (lt_trans hj hkl)] using hr
    · have hke : k = l.length := by omega
      subst hke
      rcases hc with h1 | ⟨a, ha, b, hb, hr⟩
      · left; simpa using h1
      · right
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
        refine ⟨i, j, hi, hj, ?_⟩
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hr
theorem deriv_take (Φ : CNF α) (l : List (Clause α)) (h : IsDerivation Φ l) (n : ℕ) :
    IsDerivation Φ (l.take n) := by
  intro k hk
  have hk' : k < l.length := by simp at hk; omega
  rcases h k hk' with h1 | ⟨i, j, hi, hj, hr⟩
  · left; simpa using h1
  · right
    refine ⟨i, j, hi, hj, ?_⟩
    simpa using hr
theorem mem_substLits (σ : Substitution α β) (C : Clause α) (m : Literal β) :
    m ∈ C.substLits σ ↔ ∃ l ∈ C, l.subst σ = Sum.inr m := by
  unfold Clause.substLits
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨l, hl, hm⟩
    refine ⟨l, hl, ?_⟩
    revert hm
    rcases l.subst σ with c | m' <;> simp
    intro h; rw [h]
  · rintro ⟨l, hl, hm⟩
    exact ⟨l, hl, by rw [hm]; simp⟩
theorem substLits_mono (σ : Substitution α β) {C C' : Clause α} (h : C ⊆ C') :
    C.substLits σ ⊆ C'.substLits σ := by
  intro m hm
  rw [mem_substLits] at *
  obtain ⟨l, hl, e⟩ := hm
  exact ⟨l, h hl, e⟩
theorem taut_mono {S S' : Clause β} (h : S ⊆ S') (hS : IsTautology S) : IsTautology S' := by
  obtain ⟨x, h1, h2⟩ := hS
  exact ⟨x, h h1, h h2⟩
end SUBAux
open MultiplierAssoc206.Resolution
open Classical
namespace SUBAux
variable {α β : Type}
theorem res_core (σ : Substitution α β) (π' : List (Clause β)) (C1 C2 R : Clause α)
    (hres : IsResolvent C1 C2 R)
    (h1 : C1.TriviallyTrue σ ∨ ∃ D ∈ π', D ⊆ C1.substLits σ)
    (h2 : C2.TriviallyTrue σ ∨ ∃ D ∈ π', D ⊆ C2.substLits σ) :
    R.TriviallyTrue σ ∨ (∃ D ∈ π', D ⊆ R.substLits σ) ∨
      ∃ D, (∃ a ∈ π', ∃ b ∈ π', IsResolvent a b D) ∧ D ⊆ R.substLits σ := by
  obtain ⟨x, hp, hq, rfl⟩ := hres
  by_cases hR : Clause.TriviallyTrue σ (C1.erase (x, true) ∪ C2.erase (x, false))
  · left; exact hR
  right
  unfold Clause.TriviallyTrue at hR
  push Not at hR
  obtain ⟨hR1, hR2⟩ := hR
  have hmemR1 : ∀ l ∈ C1, l ≠ (x, true) → l ∈ C1.erase (x, true) ∪ C2.erase (x, false) := by
    intro l hl hne; simp [Finset.mem_union, Finset.mem_erase, hne, hl]
  have hmemR2 : ∀ l ∈ C2, l ≠ (x, false) → l ∈ C1.erase (x, true) ∪ C2.erase (x, false) := by
    intro l hl hne; simp [Finset.mem_union, Finset.mem_erase, hne, hl]
  have hsub1 : ∀ m ∈ C1.substLits σ,
      m ∈ Clause.substLits σ (C1.erase (x, true) ∪ C2.erase (x, false)) ∨
        Literal.subst σ (x, true) = Sum.inr m := by
    intro m hm
    obtain ⟨l, hl, e⟩ := (mem_substLits σ C1 m).1 hm
    by_cases hlp : l = (x, true)
    · right; rw [← hlp]; exact e
    · left; exact (mem_substLits σ _ m).2 ⟨l, hmemR1 l hl hlp, e⟩
  have hsub2 : ∀ m ∈ C2.substLits σ,
      m ∈ Clause.substLits σ (C1.erase (x, true) ∪ C2.erase (x, false)) ∨
        Literal.subst σ (x, false) = Sum.inr m := by
    intro m hm
    obtain ⟨l, hl, e⟩ := (mem_substLits σ C2 m).1 hm
    by_cases hlp : l = (x, false)
    · right; rw [← hlp]; exact e
    · left; exact (mem_substLits σ _ m).2 ⟨l, hmemR2 l hl hlp, e⟩
  have ht1 : ∀ l ∈ C1, l.subst σ = Sum.inl true → l = (x, true) := by
    intro l hl h; by_contra hne; exact hR1 l (hmemR1 l hl hne) h
  have ht2 : ∀ l ∈ C2, l.subst σ = Sum.inl true → l = (x, false) := by
    intro l hl h; by_contra hne; exact hR1 l (hmemR2 l hl hne) h
  rcases hσ : σ x with c | ⟨v, b⟩
  · have ep : Literal.subst σ (x, true) = Sum.inl (decide (c = true)) := by
      simp [Literal.subst, hσ]
    have eq : Literal.subst σ (x, false) = Sum.inl (decide (c = false)) := by
      simp [Literal.subst, hσ]
    cases c
    · have hA : C1.substLits σ ⊆ Clause.substLits σ (C1.erase (x, true) ∪ C2.erase (x, false)) :=
        fun m hm => (hsub1 m hm).resolve_right (by rw [ep]; simp)
      have hC1 : ¬ C1.TriviallyTrue σ := by
        rintro (⟨l, hl, h⟩ | ht)
        · have := ht1 l hl h; subst this; rw [ep] at h; simp at h
        · exact hR2 (taut_mono hA ht)
      obtain ⟨D, hD, hDs⟩ := h1.resolve_left hC1
      left; exact ⟨D, hD, hDs.trans hA⟩
    · have hA : C2.substLits σ ⊆ Clause.substLits σ (C1.erase (x, true) ∪ C2.erase (x, false)) :=
        fun m hm => (hsub2 m hm).resolve_right (by rw [eq]; simp)
      have hC2 : ¬ C2.TriviallyTrue σ := by
        rintro (⟨l, hl, h⟩ | ht)
        · have := ht2 l hl h; subst this; rw [eq] at h; simp at h
        · exact hR2 (taut_mono hA ht)
      obtain ⟨D, hD, hDs⟩ := h2.resolve_left hC2
      left; exact ⟨D, hD, hDs.trans hA⟩
  · have ep : Literal.subst σ (x, true) = Sum.inr (v, b) := by simp [Literal.subst, hσ]
    have eq : Literal.subst σ (x, false) = Sum.inr (v, !b) := by simp [Literal.subst, hσ]
    set Rs := Clause.substLits σ (C1.erase (x, true) ∪ C2.erase (x, false)) with hRs
    have hs1 : ∀ m ∈ C1.substLits σ, m ∈ Rs ∨ m = (v, b) := by
      intro m hm; rcases hsub1 m hm with h | h
      · exact Or.inl h
      · rw [ep] at h; exact Or.inr (Sum.inr.inj h).symm
    have hs2 : ∀ m ∈ C2.substLits σ, m ∈ Rs ∨ m = (v, !b) := by
      intro m hm; rcases hsub2 m hm with h | h
      · exact Or.inl h
      · rw [eq] at h; exact Or.inr (Sum.inr.inj h).symm
    have tautR : (v, b) ∈ Rs → (v, !b) ∈ Rs → False := by
      intro h1 h2; apply hR2
      cases b
      · exact ⟨v, h2, h1⟩
      · exact ⟨v, h1, h2⟩
    have nTT1 : C1.TriviallyTrue σ → (v, !b) ∈ Rs := by
      rintro (⟨l, hl, h⟩ | ⟨z, hz1, hz2⟩)
      · have := ht1 l hl h; subst this; rw [ep] at h; simp at h
      · rcases hs1 _ hz1 with h1' | h1' <;> rcases hs1 _ hz2 with h2' | h2'
        · exact absurd ⟨z, h1', h2'⟩ hR2
        · simp only [Prod.mk.injEq] at h2'; obtain ⟨rfl, rfl⟩ := h2'; simpa using h1'
        · simp only [Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'; simpa using h2'
        · rw [← h1'] at h2'; simp at h2'
    have nTT2 : C2.TriviallyTrue σ → (v, b) ∈ Rs := by
      rintro (⟨l, hl, h⟩ | ⟨z, hz1, hz2⟩)
      · have := ht2 l hl h; subst this; rw [eq] at h; simp at h
      · rcases hs2 _ hz1 with h1' | h1' <;> rcases hs2 _ hz2 with h2' | h2'
        · exact absurd ⟨z, h1', h2'⟩ hR2
        · simp only [Prod.mk.injEq] at h2'; obtain ⟨rfl, hb⟩ := h2'
          have : b = true := by revert hb; cases b <;> simp
          subst this; simpa using h1'
        · simp only [Prod.mk.injEq] at h1'; obtain ⟨rfl, hb⟩ := h1'
          have : b = false := by revert hb; cases b <;> simp
          subst this; simpa using h2'
        · rw [← h1'] at h2'; simp at h2'
    rcases h1 with T1 | ⟨D1, hD1, hD1s⟩
    · have hny := nTT1 T1
      rcases h2 with T2 | ⟨D2, hD2, hD2s⟩
      · exact (tautR (nTT2 T2) hny).elim
      · left; refine ⟨D2, hD2, fun m hm => ?_⟩
        rcases hs2 m (hD2s hm) with h | h
        · exact h
        · rw [h]; exact hny
    · rcases h2 with T2 | ⟨D2, hD2, hD2s⟩
      · have hy := nTT2 T2
        left; refine ⟨D1, hD1, fun m hm => ?_⟩
        rcases hs1 m (hD1s hm) with h | h
        · exact h
        · rw [h]; exact hy
      · by_cases hy : (v, b) ∈ D1
        · by_cases hny : (v, !b) ∈ D2
          · right
            refine ⟨D1.erase (v, b) ∪ D2.erase (v, !b), ?_, ?_⟩
            · cases b
              · exact ⟨D2, hD2, D1, hD1, v, hny, hy, Finset.union_comm _ _⟩
              · exact ⟨D1, hD1, D2, hD2, v, hy, hny, rfl⟩
            · intro m hm
              rcases Finset.mem_union.1 hm with hm | hm
              · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
                exact (hs1 m (hD1s hm)).resolve_right hne
              · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
                exact (hs2 m (hD2s hm)).resolve_right hne
          · left; refine ⟨D2, hD2, fun m hm => ?_⟩
            exact (hs2 m (hD2s hm)).resolve_right (fun h => hny (h ▸ hm))
        · left; refine ⟨D1, hD1, fun m hm => ?_⟩
          exact (hs1 m (hD1s hm)).resolve_right (fun h => hy (h ▸ hm))
end SUBAux
open MultiplierAssoc206.Resolution
open Classical
namespace SUBAux
variable {α β : Type}
theorem inv (σ : Substitution α β) (Φ : CNF α) (π : List (Clause α)) (h : IsDerivation Φ π) :
    ∃ π' : List (Clause β), IsDerivation (Φ.subst σ) π' ∧ π'.length ≤ π.length ∧
      ∀ C ∈ π, C.TriviallyTrue σ ∨ ∃ D ∈ π', D ⊆ C.substLits σ := by
  induction π using List.reverseRecOn with
  | nil => exact ⟨[], fun k hk => by simp at hk, by simp, by simp⟩
  | append_singleton l c ih =>
    obtain ⟨hl, hc⟩ := (deriv_append Φ l c).1 h
    obtain ⟨π', hπ', hlen, hinv⟩ := ih hl
    have key : c.TriviallyTrue σ ∨ (∃ D ∈ π', D ⊆ c.substLits σ) ∨
        ∃ D, (D ∈ Φ.subst σ ∨ ∃ a ∈ π', ∃ b ∈ π', IsResolvent a b D) ∧
          D ⊆ c.substLits σ := by
      rcases hc with hc | ⟨a, ha, b, hb, hr⟩
      · by_cases hT : c.TriviallyTrue σ
        · exact Or.inl hT
        · right; right
          refine ⟨c.substLits σ, Or.inl ?_, subset_rfl⟩
          unfold CNF.subst
          exact Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, hT⟩, rfl⟩
      · rcases res_core σ π' a b c hr (hinv a ha) (hinv b hb) with h | h | ⟨D, hD, hDs⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨D, Or.inr hD, hDs⟩)
    rcases key with hT | hD | ⟨D, hD, hDs⟩
    · refine ⟨π', hπ', by simp; omega, fun C hC => ?_⟩
      rcases List.mem_append.1 hC with hC | hC
      · exact hinv C hC
      · rw [List.mem_singleton.1 hC]; exact Or.inl hT
    · refine ⟨π', hπ', by simp; omega, fun C hC => ?_⟩
      rcases List.mem_append.1 hC with hC | hC
      · exact hinv C hC
      · rw [List.mem_singleton.1 hC]; exact Or.inr hD
    · refine ⟨π' ++ [D], (deriv_append _ π' D).2 ⟨hπ', hD⟩, by simp; omega, fun C hC => ?_⟩
      rcases List.mem_append.1 hC with hC | hC
      · rcases hinv C hC with h | ⟨D', hD', hD's⟩
        · exact Or.inl h
        · exact Or.inr ⟨D', List.mem_append_left _ hD', hD's⟩
      · rw [List.mem_singleton.1 hC]; exact Or.inr ⟨D, by simp, hDs⟩
end SUBAux
open SUBAux in
theorem solution {α β : Type} (σ : Substitution α β) (Φ : CNF α) (π : List (Clause α))
    (hπ : IsRefutation Φ π) :
    ∃ π' : List (Clause β), IsRefutation (Φ.subst σ) π' ∧ π'.length ≤ π.length := by
  obtain ⟨hder, hlast⟩ := hπ
  obtain ⟨π', hπ', hlen, hinv⟩ := inv σ Φ π hder
  have hmem : (∅ : Clause α) ∈ π := by
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hlast
    simp
  have hnt : ¬ Clause.TriviallyTrue σ (∅ : Clause α) := by
    rintro (⟨l, hl, _⟩ | ⟨x, hx, _⟩)
    · simp at hl
    · simp [Clause.substLits] at hx
  obtain ⟨D, hD, hDs⟩ := (hinv ∅ hmem).resolve_left hnt
  have hD0 : D = ∅ := by
    apply Finset.subset_empty.1
    simpa [Clause.substLits] using hDs
  subst hD0
  obtain ⟨i, hi, hiD⟩ := List.mem_iff_getElem.1 hD
  refine ⟨π'.take (i + 1), ⟨deriv_take _ π' hπ' _, ?_⟩, ?_⟩
  · rw [List.take_add_one, List.getElem?_eq_getElem hi, hiD]
    simp
  · simp; omega
