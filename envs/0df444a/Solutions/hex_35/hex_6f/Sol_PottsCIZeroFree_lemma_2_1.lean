-- Prove2me | solution 1 for PottsCIZeroFree.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T08:57:42.561281+00:00
-- url     : https://prove2.me/submissions/40aa8b31-17f2-4f67-bf19-b2748cd77a29

import Mathlib
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

/-- Greedy list coloring: if every vertex of `T` has more admissible colors than neighbors,
the coloring `c₀` can be changed on `T` into one that is proper at every vertex of `T` and
respects the lists there. -/
theorem l21_greedy {W : Type*} [Fintype W] {q : ℕ} (H : SimpleGraph W) (L : W → Set (Fin q))
    (c₀ : W → Fin q) (T : Finset W)
    (hL : ∀ u ∈ T, {v | H.Adj u v}.ncard < (L u).ncard) :
    ∃ c : W → Fin q, (∀ u ∉ T, c u = c₀ u) ∧ (∀ u ∈ T, c u ∈ L u) ∧
      (∀ u ∈ T, ∀ v, H.Adj u v → c u ≠ c v) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨c₀, fun _ _ => rfl, by simp, by simp⟩
  | insert a T haT ih =>
    obtain ⟨c, hc0, hcL, hcp⟩ := ih (fun u hu => hL u (Finset.mem_insert_of_mem hu))
    have hcard : (c '' {v | H.Adj a v}).ncard < (L a).ncard :=
      lt_of_le_of_lt (Set.ncard_image_le (Set.toFinite _)) (hL a (Finset.mem_insert_self a T))
    obtain ⟨col, hcolL, hcolN⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hcard (Set.toFinite _)
    refine ⟨Function.update c a col, ?_, ?_, ?_⟩
    · intro u hu
      have hua : u ≠ a := fun h => hu (h ▸ Finset.mem_insert_self a T)
      rw [Function.update_of_ne hua]
      exact hc0 u (fun h => hu (Finset.mem_insert_of_mem h))
    · intro u hu
      by_cases hua : u = a
      · subst hua; simpa using hcolL
      · rw [Function.update_of_ne hua]
        exact hcL u ((Finset.mem_insert.mp hu).resolve_left hua)
    · intro u hu v huv
      by_cases hua : u = a
      · subst hua
        have hva : v ≠ u := (H.ne_of_adj huv).symm
        rw [Function.update_self, Function.update_of_ne hva]
        intro h
        exact hcolN ⟨v, huv, h.symm⟩
      · have huT : u ∈ T := (Finset.mem_insert.mp hu).resolve_left hua
        rw [Function.update_of_ne hua]
        by_cases hva : v = a
        · subst hva
          rw [Function.update_self]
          intro h
          exact hcolN ⟨u, huv.symm, h⟩
        · rw [Function.update_of_ne hva]
          exact hcp u huT v huv

variable {V : Type*} [Fintype V]

/-- A coloring of the free vertices is *valid* if it creates no monochromatic edge outside
`G[Λ]`: it avoids the colors of pinned neighbors and is proper on the free graph. -/
def L21Valid (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) : Prop :=
  (∀ u : {v // v ∉ Λ}, ∀ p, p ∈ Λ → G.Adj u p → τ p ≠ φ u) ∧
    (∀ u w : {v // v ∉ Λ}, G.Adj u w → φ u ≠ φ w)

theorem l21_mem_hardList (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (u : V)
    (c : Fin q) : c ∈ hardList G Λ τ u ↔ ∀ p, p ∈ Λ → G.Adj u p → τ p ≠ c := by
  simp only [hardList, boundaryCount]
  change Set.ncard _ = 0 ↔ _
  rw [Set.ncard_eq_zero (Set.toFinite _)]
  constructor
  · intro h p hp hadj hτ
    have : p ∈ ({p : V | p ∈ Λ ∧ G.Adj u p ∧ τ p = c} : Set V) := ⟨hp, hadj, hτ⟩
    rw [h] at this; exact this
  · intro h
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hp, hadj, hτ⟩ => h p hp hadj hτ

theorem l21_pin_subset (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag} ⊆
      {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
  rintro e ⟨he, hΛ, hd⟩
  refine ⟨he, ?_⟩
  induction e using Sym2.ind with
  | h a b =>
    have ha : a ∈ Λ := hΛ a (Sym2.mem_mk_left a b)
    have hb : b ∈ Λ := hΛ b (Sym2.mem_mk_right a b)
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
    simp [extend, ha, hb, hd]

theorem l21_mono_subset_iff (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} ⊆
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag} ↔
      L21Valid G Λ τ φ := by
  constructor
  · intro h
    refine ⟨fun u p hp hadj hτ => ?_, fun u w hadj hφ => ?_⟩
    · have hmem : s(u.1, p) ∈
          {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
        refine ⟨hadj, ?_⟩
        simp [Sym2.map_mk, extend, u.2, hp, hτ]
      exact u.2 ((h hmem).2.1 u.1 (Sym2.mem_mk_left _ _))
    · have hmem : s(u.1, w.1) ∈
          {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
        refine ⟨hadj, ?_⟩
        simp [Sym2.map_mk, extend, u.2, w.2, hφ]
      exact u.2 ((h hmem).2.1 u.1 (Sym2.mem_mk_left _ _))
  · rintro ⟨hL, hP⟩ e ⟨he, hd⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
      by_cases ha : a ∈ Λ <;> by_cases hb : b ∈ Λ
      · refine ⟨he, ?_, ?_⟩
        · intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        · simpa [Sym2.map_mk, extend, ha, hb] using hd
      · exfalso
        simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
        exact hL ⟨b, hb⟩ a ha he.symm hd
      · exfalso
        simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
        exact hL ⟨a, ha⟩ b hb he hd.symm
      · exfalso
        simp only [extend, ha, hb, dif_neg, not_false_eq_true] at hd
        exact hP ⟨a, ha⟩ ⟨b, hb⟩ he hd

theorem l21_pinExp_eq_zero_iff (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) : pinExp G Λ τ φ = 0 ↔ L21Valid G Λ τ φ := by
  rw [← l21_mono_subset_iff, pinExp, monoCount, pinnedMono, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    exact (Set.eq_of_subset_of_ncard_le (l21_pin_subset G Λ τ φ) h (Set.toFinite _)).symm.subset
  · intro h
    exact Set.ncard_le_ncard h (Set.toFinite _)

/-- `Ẑ^τ_G(0)` counts the valid colorings of the free vertices. -/
theorem l21_normPinnedAt_zero (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) :
    normPinnedAt G Λ τ 0 = ((Finset.univ.filter (L21Valid G Λ τ)).card : ℝ) := by
  unfold normPinnedAt
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [zero_pow_eq]
  by_cases h : L21Valid G Λ τ φ
  · rw [if_pos ((l21_pinExp_eq_zero_iff G Λ τ φ).mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h ((l21_pinExp_eq_zero_iff G Λ τ φ).mp h')), if_neg h]; simp

/-- First half of Lemma 2.1: `|L^τ(u)| ≥ deg_{G^τ}(u) + 1`. -/
theorem l21_card_hardList {q Δ : ℕ} (hq : Δ + 1 ≤ q) (G : SimpleGraph V) (hG : MaxDegLE G Δ)
    (Λ : Set V) (τ : V → Fin q) (u : V) :
    freeDegree G Λ u + 1 ≤ (hardList G Λ τ u).ncard := by
  have hN : (G.neighborSet u).ncard ≤ Δ := hG u
  have hsplit : G.neighborSet u = {p | p ∈ Λ ∧ G.Adj u p} ∪ {w | w ∉ Λ ∧ G.Adj u w} := by
    ext w
    by_cases hw : w ∈ Λ <;> simp [hw]
  have hdisj : Disjoint {p | p ∈ Λ ∧ G.Adj u p} {w | w ∉ Λ ∧ G.Adj u w} :=
    Set.disjoint_left.mpr (fun w h1 h2 => h2.1 h1.1)
  have hcard := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hcompl : (hardList G Λ τ u)ᶜ ⊆ τ '' {p | p ∈ Λ ∧ G.Adj u p} := by
    intro c hc
    rw [Set.mem_compl_iff, l21_mem_hardList] at hc
    push Not at hc
    obtain ⟨p, hp, hadj, hτ⟩ := hc
    exact ⟨p, ⟨hp, hadj⟩, hτ⟩
  have h1 := Set.ncard_le_ncard hcompl (Set.toFinite _)
  have h2 := Set.ncard_image_le (f := τ) (s := {p | p ∈ Λ ∧ G.Adj u p}) (Set.toFinite _)
  have h3 := Set.ncard_add_ncard_compl (hardList G Λ τ u)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  rw [hsplit, hcard] at hN
  unfold freeDegree
  omega

theorem l21_ncard_free (G : SimpleGraph V) (Λ : Set V) (u : {v // v ∉ Λ}) :
    {w | (G.comap Subtype.val).Adj u w}.ncard = freeDegree G Λ u := by
  rw [freeDegree, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  constructor
  · rintro ⟨⟨w, hw⟩, hadj, rfl⟩
    exact ⟨hw, by simpa using hadj⟩
  · rintro ⟨hw, hadj⟩
    exact ⟨⟨w, hw⟩, by simpa using hadj, rfl⟩

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hΔ : 0 < Δ) (hq : Δ + 1 ≤ q) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) :
    (∀ u, u ∉ Λ → freeDegree G Λ u + 1 ≤ (hardList G Λ τ u).ncard) ∧
      0 < normPinnedAt G Λ τ 0 := by
  refine ⟨fun u _ => l21_card_hardList hq G hG Λ τ u, ?_⟩
  rw [l21_normPinnedAt_zero]
  -- a valid coloring exists by greedy list coloring of the free graph
  obtain ⟨c, -, hcL, hcp⟩ := l21_greedy (G.comap Subtype.val)
    (fun u : {v // v ∉ Λ} => hardList G Λ τ u) (fun _ => ⟨0, by omega⟩) Finset.univ (by
      intro u _
      rw [l21_ncard_free]
      exact l21_card_hardList hq G hG Λ τ u)
  have hvalid : L21Valid G Λ τ c := by
    refine ⟨fun u p hp hadj => ?_, fun u w hadj => hcp u (Finset.mem_univ _) w hadj⟩
    have := hcL u (Finset.mem_univ _)
    rw [l21_mem_hardList] at this
    exact this p hp hadj
  have : 0 < (Finset.univ.filter (L21Valid G Λ τ)).card :=
    Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩⟩
  exact_mod_cast this
