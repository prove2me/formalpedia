-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_support_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:00:01.131881+00:00
-- url     : https://prove2.me/submissions/94c23215-6bb4-44f7-980b-1a1df46daf89

import Theorems.hex_f3.hex_dd.Thm_FullHolant_Supplement_lemma_F_6_20_component_dimension
import Theorems.hex_7c.hex_87.Thm_FullHolant_Supplement_lemma_F_6_20_four_cycle

set_option autoImplicit false

open Finset FullHolant.Supplement

theorem solution {m : ℕ} (σ : Fin 3 → Fin m → Fin m) (hσ : ∀ k u, σ k (σ k u) = u)
    (hσf : ∀ k u, σ k u ≠ u) (x : Fin 3 → Fin m → Bool)
    (hcov : ∀ (k : Fin 3) (y : Fin m → Bool),
      (∀ u, (y u ^^ y (σ k u)) = (x k u ^^ x k (σ k u))) →
      ∃ l, l ≠ k ∧ ∀ u, (y u ^^ y (σ l u)) = (x l u ^^ x l (σ l u)))
    (hne : ¬ ∀ y : Fin m → Bool, (∀ u, (y u ^^ y (σ 0 u)) = (x 0 u ^^ x 0 (σ 0 u))) ↔
      (∀ u, (y u ^^ y (σ 1 u)) = (x 1 u ^^ x 1 (σ 1 u)))) :
    (univ.filter (fun u => σ 0 u ≠ σ 1 u)).card = 4 := by
  classical
  set P : Fin 3 → (Fin m → Bool) → Prop :=
    fun k y => ∀ u, (y u ^^ y (σ k u)) = (x k u ^^ x k (σ k u)) with hP
  set S : Fin 3 → Finset (Fin m → Bool) := fun k => univ.filter (P k) with hS
  have memS : ∀ k y, y ∈ S k ↔ P k y := by intro k y; simp [hS]
  -- the union graphs
  set Gr : Fin 3 → Fin 3 → SimpleGraph (Fin m) :=
    fun k l => SimpleGraph.fromRel (fun u v => v = σ k u ∨ v = σ l u) with hGrdef
  have hGr : ∀ k l u v, (Gr k l).Adj u v ↔ u ≠ v ∧ (v = σ k u ∨ v = σ l u) := by
    intro k l u v
    simp only [hGrdef, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rcases h' with (h' | h') | (h' | h')
      · exact Or.inl h'
      · exact Or.inr h'
      · left; rw [h', hσ]
      · right; rw [h', hσ]
    · rintro ⟨h, h'⟩
      exact ⟨h, Or.inl h'⟩
  -- intersections of cosets through a common point
  have hint : ∀ k l (z : Fin m → Bool), P k z → P l z →
      (S k ∩ S l).card = 2 ^ Nat.card (Gr k l).ConnectedComponent := by
    intro k l z hzk hzl
    have h := (lemma_F_6_20_component_dimension (σ k) (σ l) (hσ k) (hσ l) (Gr k l)
      (hGr k l)).2 z
    rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext y
    simp only [mem_inter, memS, mem_filter, mem_univ, true_and, hP]
    constructor
    · rintro ⟨h1, h2⟩ u
      exact ⟨(h1 u).trans (hzk u).symm, (h2 u).trans (hzl u).symm⟩
    · intro h
      exact ⟨fun u => (h u).1.trans (hzk u), fun u => (h u).2.trans (hzl u)⟩
  have hxk : ∀ k, P k (x k) := fun k u => rfl
  have hSk : ∀ k, (S k).card = 2 ^ Nat.card (Gr k k).ConnectedComponent := by
    intro k
    rw [← inter_self (S k)]
    exact hint k k (x k) (hxk k) (hxk k)
  -- a single perfect matching has m/2 components
  have hcompk : ∀ k, 2 * Nat.card (Gr k k).ConnectedComponent = m := by
    intro k
    have hreach : ∀ u v, (Gr k k).Reachable u v → v = u ∨ v = σ k u := by
      intro u
      have step : ∀ w y, (w = u ∨ w = σ k u) → (Gr k k).Adj w y → (y = u ∨ y = σ k u) := by
        intro w y hw hwy
        have hy : y = σ k w := by
          rcases ((hGr k k w y).mp hwy).2 with h | h <;> exact h
        rcases hw with hw | hw
        · right; rw [hy, hw]
        · left; rw [hy, hw, hσ]
      have key : ∀ a b (p : (Gr k k).Walk a b), (a = u ∨ a = σ k u) → (b = u ∨ b = σ k u) := by
        intro a b p
        induction p with
        | nil => exact id
        | cons h _ ih => exact fun ha => ih (step _ _ ha h)
      intro v ⟨p⟩
      exact key u v p (Or.inl rfl)
    letI : Fintype (Gr k k).ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hfib := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m)))
      (t := (univ : Finset (Gr k k).ConnectedComponent))
      (f := (Gr k k).connectedComponentMk) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at hfib
    refine Eq.trans ?_ hfib.symm
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    apply sum_congr rfl
    intro c _
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      have hadj : (Gr k k).Adj u (σ k u) := (hGr k k u (σ k u)).mpr ⟨(hσf k u).symm, Or.inl rfl⟩
      have hset : univ.filter (fun v => (Gr k k).connectedComponentMk v =
          (Gr k k).connectedComponentMk u) = {u, σ k u} := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro h
          exact hreach u v (SimpleGraph.ConnectedComponent.eq.mp h).symm
        · rintro (h | h)
          · rw [h]
          · rw [h]; exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm
      rw [hset, card_insert_of_notMem (by simp only [mem_singleton]; exact (hσf k u).symm),
        card_singleton]
  -- all three cosets have the same size
  have hsame : ∀ k l, (S k).card = (S l).card := by
    intro k l
    rw [hSk, hSk]
    have h1 := hcompk k
    have h2 := hcompk l
    congr 1
    omega
  -- a proper intersection has at most half the points
  have hhalf : ∀ k l, ¬ (S k ⊆ S l) → 2 * (S k ∩ S l).card ≤ (S k).card := by
    intro k l hns
    by_cases hem : (S k ∩ S l).Nonempty
    · obtain ⟨z, hz⟩ := hem
      rw [mem_inter, memS, memS] at hz
      have hlt : (S k ∩ S l).card < (S k).card := by
        apply card_lt_card
        refine ⟨inter_subset_left, fun h => hns ?_⟩
        intro y hy
        exact (mem_inter.mp (h hy)).2
      rw [hint k l z hz.1 hz.2, hSk k] at hlt ⊢
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
      calc 2 * 2 ^ Nat.card (Gr k l).ConnectedComponent
          = 2 ^ (Nat.card (Gr k l).ConnectedComponent + 1) := by ring
        _ ≤ 2 ^ Nat.card (Gr k k).ConnectedComponent :=
            Nat.pow_le_pow_right (by norm_num) this
    · rw [not_nonempty_iff_eq_empty.mp hem]
      simp
  -- equal size and inclusion give equality
  have heqsub : ∀ k l, S k ⊆ S l → S k = S l := fun k l h =>
    eq_of_subset_of_card_le h (hsame l k).le
  have hS01 : S 0 ≠ S 1 := by
    intro h
    apply hne
    intro y
    have e0 := memS 0 y
    have e1 := memS 1 y
    rw [h] at e0
    exact e0.symm.trans e1
  have hns1 : ¬ (S 0 ⊆ S 1) := fun h => hS01 (heqsub 0 1 h)
  have hns2 : ¬ (S 0 ⊆ S 2) := by
    intro h
    have h02 := heqsub 0 2 h
    apply hS01
    symm
    apply heqsub 1 0
    intro y hy
    obtain ⟨l, hl, hly⟩ := hcov 1 y ((memS 1 y).mp hy)
    fin_cases l
    · exact (memS 0 y).mpr hly
    · exact absurd rfl hl
    · rw [h02]; exact (memS 2 y).mpr hly
  -- S 0 is covered by its intersections with the other two cosets
  have hcover : S 0 ⊆ (S 0 ∩ S 1) ∪ (S 0 ∩ S 2) := by
    intro y hy
    obtain ⟨l, hl, hly⟩ := hcov 0 y ((memS 0 y).mp hy)
    fin_cases l
    · exact absurd rfl hl
    · exact mem_union_left _ (mem_inter.mpr ⟨hy, (memS 1 y).mpr hly⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hy, (memS 2 y).mpr hly⟩)
  have hA := hhalf 0 1 hns1
  have hB := hhalf 0 2 hns2
  have hU := (card_le_card hcover).trans (card_union_le _ _)
  have hexact : 2 * (S 0 ∩ S 1).card = (S 0).card := by omega
  have hpos : 0 < (S 0).card := card_pos.mpr ⟨x 0, (memS 0 (x 0)).mpr (hxk 0)⟩
  have hne01 : (S 0 ∩ S 1).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨z, hz⟩ := hne01
  rw [mem_inter, memS, memS] at hz
  rw [hint 0 1 z hz.1 hz.2, hSk 0] at hexact
  have hpow : Nat.card (Gr 0 1).ConnectedComponent + 1 = Nat.card (Gr 0 0).ConnectedComponent := by
    apply Nat.pow_right_injective (le_refl 2)
    simp only
    rw [pow_succ, mul_comm]
    exact hexact
  have hb : 2 * (Nat.card (Gr 0 1).ConnectedComponent + 1) = m := by
    rw [hpow]; exact hcompk 0
  exact lemma_F_6_20_four_cycle (σ 0) (σ 1) (hσ 0) (hσ 1) (hσf 0) (hσf 1) (Gr 0 1) (hGr 0 1) hb
