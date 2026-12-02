-- Prove2me | solution 1 for MaxIsoVertexCuts.Shredders.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:47:40.079044+00:00
-- url     : https://prove2.me/submissions/0a68ea70-b0de-431f-8bc0-4529446c6541

import Definitions.hex_38.hex_38.Def_MaxIsoVertexCuts_Shredders_CollectionTargets
import Theorems.hex_45.hex_94.Thm_MaxIsoVertexCuts_Shredders_proposition_3_3

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Shore

theorem mem_nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ HypRecov.nbhd G L ↔ v ∉ L ∧ ∃ u ∈ L, G.Adj u v := by
  simp [HypRecov.nbhd]

theorem mem_cN {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ closedNbhd G L ↔ v ∈ L ∨ ∃ u ∈ L, G.Adj u v := by
  unfold closedNbhd
  rw [Finset.mem_union, mem_nbhd]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hv : v ∈ L
      · exact Or.inl hv
      · exact Or.inr ⟨hv, h⟩

theorem cN_mono {n : ℕ} (G : SimpleGraph (Fin n)) {X Y : VSet n} (h : X ⊆ Y) :
    closedNbhd G X ⊆ closedNbhd G Y := by
  intro v hv
  rw [mem_cN] at hv ⊢
  rcases hv with hv | ⟨u, hu, hadj⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨u, h hu, hadj⟩

theorem cN_union {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : VSet n) :
    closedNbhd G (X ∪ Y) ⊆ closedNbhd G X ∪ closedNbhd G Y := by
  intro v hv
  rw [mem_cN] at hv
  rw [Finset.mem_union, mem_cN, mem_cN]
  rcases hv with hv | ⟨u, hu, hadj⟩
  · rcases Finset.mem_union.1 hv with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rcases Finset.mem_union.1 hu with h | h
    · exact Or.inl (Or.inr ⟨u, h, hadj⟩)
    · exact Or.inr (Or.inr ⟨u, h, hadj⟩)

theorem weight_mono {n : ℕ} (w : Fin n → ℝ) (hw : Positive w) {S S' : VSet n} (h : S ⊆ S') :
    weight w S ≤ weight w S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => (hw v).le)

def Feas {n : ℕ} (G : SimpleGraph (Fin n)) (X Y L : VSet n) : Prop :=
  X ⊆ L ∧ Disjoint (closedNbhd G L) Y

def cutOf {n : ℕ} (G : SimpleGraph (Fin n)) (L : VSet n) : Cut n :=
  ⟨L, HypRecov.nbhd G L, Finset.univ \ closedNbhd G L⟩

theorem cutOf_isXY {n : ℕ} (G : SimpleGraph (Fin n)) {X Y L : VSet n} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hXY : Disjoint X Y) (h : Feas G X Y L) : IsXYCut G X Y (cutOf G L) := by
  refine ⟨hX, hY, hXY, ⟨?_, ?_, ?_, ?_, ?_⟩, h.1, ?_⟩
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    exact ((mem_nbhd G L v).1 hv').1 hv
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
    exact hv' (Finset.mem_union_left _ hv)
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
    exact hv' (Finset.mem_union_right _ hv)
  · ext v
    simp only [cutOf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ closedNbhd G L
    · rcases Finset.mem_union.1 hv with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · exact Or.inr hv
  · intro u hu v hv hadj
    simp only [cutOf, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    apply hv
    rw [mem_cN]
    exact Or.inr ⟨u, hu, hadj⟩
  · intro y hy
    simp only [cutOf, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hc
    exact Finset.disjoint_left.1 h.2 hc hy

theorem nbhd_sub_sep {n : ℕ} {G : SimpleGraph (Fin n)} {c : Cut n} (hc : IsCut G c) :
    HypRecov.nbhd G c.L ⊆ c.S := by
  intro v hv
  rw [mem_nbhd] at hv
  obtain ⟨hvL, u, hu, hadj⟩ := hv
  have hall : v ∈ c.L ∪ c.S ∪ c.R := by rw [hc.2.2.2.1]; exact Finset.mem_univ _
  rcases Finset.mem_union.1 hall with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact absurd h hvL
    · exact h
  · exact absurd hadj (hc.2.2.2.2 u hu v h)

theorem feas_of_cut {n : ℕ} {G : SimpleGraph (Fin n)} {X Y : VSet n} {c : Cut n}
    (h : IsXYCut G X Y c) : Feas G X Y c.L := by
  obtain ⟨_, _, _, hc, hXL, hYR⟩ := h
  refine ⟨hXL, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hvY
  have hR := hYR hvY
  rcases Finset.mem_union.1 hv with h | h
  · exact Finset.disjoint_left.1 hc.2.1 h hR
  · exact Finset.disjoint_left.1 hc.2.2.1 (nbhd_sub_sep hc h) hR

theorem minShore_iff {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w)
    {X Y L : VSet n} (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y) :
    IsMinShore G w X Y L ↔ Feas G X Y L ∧
      ∀ L', Feas G X Y L' → weight w (HypRecov.nbhd G L) ≤ weight w (HypRecov.nbhd G L') := by
  constructor
  · rintro ⟨c, ⟨hc, hmin⟩, rfl⟩
    refine ⟨feas_of_cut hc, fun L' hL' => ?_⟩
    have h1 := hmin _ (cutOf_isXY G hX hY hXY hL')
    exact (weight_mono w hw (nbhd_sub_sep hc.2.2.2.1)).trans h1
  · rintro ⟨hF, hmin⟩
    refine ⟨cutOf G L, ⟨cutOf_isXY G hX hY hXY hF, fun d hd => ?_⟩, rfl⟩
    exact (hmin _ (feas_of_cut hd)).trans (weight_mono w hw (nbhd_sub_sep hd.2.2.2.1))

end MaxIsoVertexCuts.Shredders.Dev.Shore
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.L34

open Dev.Shore

theorem ssub_ne {n : ℕ} {A T : VSet n} (h : A ⊂ T) : (T \ A).Nonempty :=
  Finset.sdiff_nonempty.2 h.2

end MaxIsoVertexCuts.Shredders.Dev.L34

namespace MaxIsoVertexCuts.Shredders

open Dev.Shore Dev.L34 in
theorem chk_lemma_3_4 {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (T A B LA LB : VSet n) (hT : Independent G T)
    (hA : A.Nonempty) (hAB : A ⊆ B) (hBT : B ⊂ T)
    (hLA : IsMinShore G w A (T \ A) LA) (hLB : IsMinShore G w B (T \ B) LB) :
    IsMinShore G w A (T \ A) (LA ∩ LB) ∧ IsMinShore G w B (T \ B) (LA ∪ LB) := by
  have hBne : B.Nonempty := hA.mono hAB
  have hATne : (T \ A).Nonempty := ssub_ne (lt_of_le_of_lt hAB hBT)
  have hBTne : (T \ B).Nonempty := ssub_ne hBT
  have hdA : Disjoint A (T \ A) := Finset.disjoint_sdiff
  have hdB : Disjoint B (T \ B) := Finset.disjoint_sdiff
  rw [minShore_iff G w hw hA hATne hdA] at hLA ⊢
  rw [minShore_iff G w hw hBne hBTne hdB] at hLB ⊢
  obtain ⟨⟨hA1, hA2⟩, hAmin⟩ := hLA
  obtain ⟨⟨hB1, hB2⟩, hBmin⟩ := hLB
  have hsub : T \ B ⊆ T \ A := Finset.sdiff_subset_sdiff (le_refl _) hAB
  have F1 : Feas G A (T \ A) (LA ∩ LB) :=
    ⟨Finset.subset_inter hA1 (hAB.trans hB1),
      Finset.disjoint_of_subset_left (cN_mono G Finset.inter_subset_left) hA2⟩
  have F2 : Feas G B (T \ B) (LA ∪ LB) :=
    ⟨hB1.trans Finset.subset_union_right,
      Finset.disjoint_of_subset_left (cN_union G LA LB) (Finset.disjoint_union_left.2
        ⟨Finset.disjoint_of_subset_right hsub hA2, hB2⟩)⟩
  have hP := (proposition_3_3 G w hw LA LB).1
  have h1 := hAmin _ F1
  have h2 := hBmin _ F2
  unfold boundaryWeight at hP
  refine ⟨⟨F1, fun L' hL' => ?_⟩, ⟨F2, fun L' hL' => ?_⟩⟩
  · have := hAmin L' hL'
    linarith
  · have := hBmin L' hL'
    linarith

end MaxIsoVertexCuts.Shredders
end
end

theorem solution : type_of% @MaxIsoVertexCuts.Shredders.chk_lemma_3_4 := @MaxIsoVertexCuts.Shredders.chk_lemma_3_4
