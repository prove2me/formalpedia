-- Prove2me | solution 1 for TuranStability.CliqueCounting.countingStatement_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:47:39.949903+00:00
-- url     : https://prove2.me/submissions/7f4ecf6b-638c-41a7-94de-b07ff669dfc7

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Theorems.hex_05.hex_bd.Thm_TuranStability_CliqueCounting_card_badVertices_lt

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace CliqueCounting
theorem _root_.solution {r : ℕ} (hr : 1 ≤ r) (ih : CountingStatement G r) :
    CountingStatement G (r + 1) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  intro s η d hη hη1 hd hηd hs
  simp only [Nat.add_sub_cancel] at hηd ih ⊢
  push_cast at hηd
  set j1 : Fin (k + 1 + 1) := ⟨1, by omega⟩
  have hd1 : d ≤ 1 :=
    (hs 0 j1 (by simp [j1]) _ subset_rfl _ subset_rfl
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hη1)
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hη1)).trans
      (by exact_mod_cast edgeDensity_le_one _ _ _)
  have hdk : d ^ k ≤ 1 := pow_le_one₀ hd.le hd1
  have hdk1 : d ^ (k + 1) = d * d ^ k := by ring
  have hrη : ((k : ℝ) + 1) * η ≤ 1 / 2 := by nlinarith
  -- bad vertices
  let Bad : Fin (k + 1) → Finset α := fun i =>
    {x ∈ s 0 | (#{y ∈ s i.succ | G.Adj x y} : ℝ) < d * #(s i.succ)}
  have hBad : ∀ i, (#(Bad i) : ℝ) < η * #(s 0) := fun i =>
    card_badVertices_lt G hd (mul_le_of_le_one_left (Nat.cast_nonneg _) hη1)
      fun A hA hA' hT => hs 0 i.succ (Fin.succ_ne_zero i).symm A hA _ subset_rfl hA' hT
  let X := (s 0).filter (fun x => ∀ i, x ∉ Bad i)
  have hX : (#(s 0) : ℝ) / 2 ≤ #X := by
    have hsub : s 0 ⊆ X ∪ univ.biUnion Bad := by
      intro x hx
      by_cases h : ∀ i, x ∉ Bad i
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, hi⟩)
    have h1 : (#(s 0) : ℝ) ≤ #X + ∑ i, (#(Bad i) : ℝ) := by
      have := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
      exact_mod_cast this
    have h2 : ∑ i, (#(Bad i) : ℝ) ≤ ∑ _i : Fin (k + 1), η * #(s 0) :=
      sum_le_sum fun i _ => (hBad i).le
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    have : (0 : ℝ) ≤ #(s 0) := Nat.cast_nonneg _
    nlinarith
  -- neighbourhoods
  let s' : α → Fin (k + 1) → Finset α := fun x i => {y ∈ s i.succ | G.Adj x y}
  let C' : α → Finset (Fin (k + 1) → α) := fun x =>
    {t ∈ Fintype.piFinset (s' x) | ∀ i j, i ≠ j → G.Adj (t i) (t j)}
  have hC' : ∀ x ∈ X, d ^ (k + 1).choose 2 / 2 ^ (k + 1) *
      (d ^ (k + 1) * ∏ i : Fin (k + 1), (#(s i.succ) : ℝ)) ≤ #(C' x) := by
    intro x hx
    have hx' := (mem_filter.1 hx).2
    have hs'card : ∀ i, d * #(s i.succ) ≤ #(s' x i) := fun i => by
      have := hx' i
      simp only [Bad, mem_filter, not_and, not_lt] at this
      exact this (mem_filter.1 hx).1
    have hη' : 2 * ((k : ℝ) + 1) * (η / d) ≤ d ^ k := by
      rw [mul_div_assoc', div_le_iff₀ hd]; nlinarith
    have hη'1 : η / d ≤ 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have : 0 < η / d := div_pos hη hd
      nlinarith
    have := ih (s' x) (η / d) d (div_pos hη hd) hη'1 hd (by push_cast; exact hη') (by
      intro i j hij A hA B hB hA' hB'
      refine hs i.succ j.succ ((Fin.succ_injective _).ne hij) A
        (hA.trans (filter_subset _ _)) B (hB.trans (filter_subset _ _)) ?_ ?_
      · calc η * (#(s i.succ) : ℝ) = η / d * (d * #(s i.succ)) := by field_simp
          _ ≤ η / d * #(s' x i) := by gcongr; exact hs'card i
          _ ≤ _ := hA'
      · calc η * (#(s j.succ) : ℝ) = η / d * (d * #(s j.succ)) := by field_simp
          _ ≤ η / d * #(s' x j) := by gcongr; exact hs'card j
          _ ≤ _ := hB')
    refine le_trans ?_ this
    gcongr
    calc d ^ (k + 1) * ∏ i : Fin (k + 1), (#(s i.succ) : ℝ)
        = ∏ i : Fin (k + 1), (d * #(s i.succ)) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := prod_le_prod (fun i _ => mul_nonneg hd.le (Nat.cast_nonneg _)) fun i _ => hs'card i
  -- prepend
  have hinj : #(X.sigma C') ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} := by
    refine card_le_card_of_injOn (fun p => Fin.cons p.1 p.2) ?_ ?_
    · rintro ⟨x, t⟩ hp
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hp
      obtain ⟨hx, ht⟩ := hp
      simp only [C', mem_filter, Fintype.mem_piFinset, s'] at ht
      obtain ⟨ht1, ht2⟩ := ht
      simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset]
      refine ⟨fun i => Fin.cases (mem_filter.1 hx).1 (fun i => (ht1 i).1) i, ?_⟩
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (ht1 j).2
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using ((ht1 i).2).symm
        | succ j => simpa using ht2 i j fun h => hij (by rw [h])
    · rintro ⟨x, t⟩ _ ⟨y, u⟩ _ h
      simp only [Fin.cons_inj] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  rw [Finset.card_sigma] at hinj
  have hsum : ∑ x ∈ X, d ^ (k + 1).choose 2 / 2 ^ (k + 1) *
      (d ^ (k + 1) * ∏ i : Fin (k + 1), (#(s i.succ) : ℝ)) ≤ ∑ x ∈ X, (#(C' x) : ℝ) :=
    sum_le_sum hC'
  rw [sum_const, nsmul_eq_mul] at hsum
  have hfin := (Nat.cast_le (α := ℝ)).2 hinj
  rw [Nat.cast_sum] at hfin
  refine le_trans ?_ (hsum.trans hfin)
  rw [Fin.prod_univ_succ, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
  have hK : (0 : ℝ) ≤ d ^ (k + 1).choose 2 / 2 ^ (k + 1) *
      (d ^ (k + 1) * ∏ i : Fin (k + 1), (#(s i.succ) : ℝ)) :=
    mul_nonneg (div_nonneg (pow_nonneg hd.le _) (pow_nonneg zero_le_two _))
      (mul_nonneg (pow_nonneg hd.le _) (prod_nonneg fun i _ => Nat.cast_nonneg _))
  calc d ^ (k + 1 + (k + 1).choose 2) / 2 ^ (k + 1 + 1) *
        ((#(s 0) : ℝ) * ∏ i : Fin (k + 1), (#(s i.succ) : ℝ))
      = (#(s 0) : ℝ) / 2 * (d ^ (k + 1).choose 2 / 2 ^ (k + 1) *
      (d ^ (k + 1) * ∏ i : Fin (k + 1), (#(s i.succ) : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hX hK
end CliqueCounting
