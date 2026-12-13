-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveResidueRootFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:13.978338+00:00
-- url     : https://prove2.me/submissions/580c232a-e406-41b4-9bf4-bd0077fd4199

import Mathlib
import Theorems.hex_a2.hex_be.Thm_RefractedLevy2010_Bridges_finiteNextPole
import Theorems.hex_99.hex_6f.Thm_RefractedLevy2010_Bridges_positiveResidueAdjacentRoot

open Set Finset Filter
open scoped Topology BigOperators
noncomputable section

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (ha : Function.Injective a) (hb : ∀ i, 0 < b i)
    (i₀ : ι) (ha0 : a i₀ = 0) (hNeg : ∀ i ≠ i₀, a i < 0)
    (c p : ℝ) (hc : 0 < c) (hp : 0 < p)
    (hp0 : c-∑ i,b i/(p-a i)=0) :
    let F (t : ℝ) := c-∑ i,b i/(t-a i)
    ∃ T : ι → ℝ, Function.Injective T ∧ T i₀ = p ∧
      (∀ i ≠ i₀, T i < 0) ∧
      (∀ i j, T i ≠ a j) ∧
      (∀ i,F (T i)=0) ∧
      ∀ t, (∀ j,t ≠ a j) → (F t=0 ↔ ∃ i,t=T i) := by
  intro F
  have hNonpos (j : ι) : a j ≤ 0 := by
    by_cases H : j=i₀
    · rw [H,ha0]
    · exact (hNeg j H).le
  obtain ⟨next,hNext,hCover⟩ := RefractedLevy2010.Bridges.finiteNextPole a ha i₀ ha0 hNeg
  have hExists (i : ι) : ∃ t, (i=i₀ → t=p) ∧ (i≠i₀ → t∈Ioo (a i) (a (next i)) ∧ F t=0) := by
    by_cases hi : i=i₀
    · exact ⟨p,fun _ => rfl,fun H => False.elim (H hi)⟩
    · obtain ⟨h1,h2⟩ := hNext i hi
      obtain ⟨t,ht,_⟩ := RefractedLevy2010.Bridges.positiveResidueAdjacentRoot a b ha hb c i (next i) h1 h2
      exact ⟨t,fun H => False.elim (hi H),fun _ => ht⟩
  choose T hT using hExists
  have hTop : T i₀ = p := (hT i₀).1 rfl
  have hNegT (i : ι) (hi : i≠i₀) : T i < 0 := ((hT i).2 hi).1.2.trans_le (hNonpos _)
  have hRoots (i : ι) : F (T i)=0 := by
    by_cases H : i=i₀
    · rw [H,hTop]
      exact hp0
    · exact ((hT i).2 H).2
  have hlo (i : ι) : a i < T i := by
    by_cases H : i=i₀
    · simpa only [H,ha0,hTop] using hp
    · exact ((hT i).2 H).1.1
  have hOrd (i j : ι) (hij : a i < a j) : T i < T j := by
    have hi : i≠i₀ := fun H => (by simpa only [H,ha0] using hij : 0 < a j).not_ge (hNonpos j)
    have hAbove := ((hNext i hi).2 j).resolve_left hij.not_ge
    exact (((hT i).2 hi).1.2.trans_le hAbove).trans (hlo j)
  have hInj : Function.Injective T := by
    intro i j h
    rcases lt_trichotomy (a i) (a j) with H|H|H
    · exact False.elim ((hOrd i j H).ne h)
    · exact ha H
    · exact False.elim ((hOrd j i H).ne h.symm)
  have hNoPole (i j : ι) : T i ≠ a j := by
    by_cases hi : i=i₀
    · rw [hi,hTop]
      exact (hNonpos j).trans_lt hp |>.ne'
    · rcases (hNext i hi).2 j with H|H
      · exact (H.trans_lt (hlo i)).ne'
      · exact (((hT i).2 hi).1.2.trans_le H).ne
  have hMono : StrictMonoOn F (Ioi 0) := by
    intro s hs t ht hst
    have H (i : ι) : b i/(t-a i) < b i/(s-a i) :=
      div_lt_div_of_pos_left (hb i) (sub_pos.mpr ((hNonpos i).trans_lt hs)) (sub_lt_sub_right hst _)
    have hSum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨i₀,Finset.mem_univ i₀⟩
      (fun i _ => H i)
    dsimp only [F]
    linarith
  refine ⟨T,hInj,hTop,hNegT,hNoPole,hRoots,?_⟩
  intro t ht
  constructor
  · intro hF
    rcases lt_or_gt_of_ne (by simpa only [ha0] using ht i₀ : t ≠ 0) with hz|hz
    · have hh : ∃ i,a i < t := by
        by_contra H
        have hh : ∀ i,t < a i := fun i =>
          lt_of_le_of_ne (le_of_not_gt (fun h => H ⟨i,h⟩)) (ht i)
        have hsum : (∑ i,b i/(t-a i)) ≤ 0 :=
          Finset.sum_nonpos (fun i _ => (div_neg_of_pos_of_neg (hb i) (sub_neg.mpr (hh i))).le)
        change c-∑ i,b i/(t-a i)=0 at hF
        linarith only [hF,hc,hsum]
      obtain ⟨i,hi,hit⟩ := hCover t hz ht hh
      obtain ⟨h1,h2⟩ := hNext i hi
      obtain ⟨u,hu,huniq⟩ := RefractedLevy2010.Bridges.positiveResidueAdjacentRoot a b ha hb c i (next i) h1 h2
      exact ⟨i,(huniq t ⟨hit,hF⟩).trans (huniq (T i) ((hT i).2 hi)).symm⟩
    · exact ⟨i₀, (hMono.injOn hz hp (hF.trans hp0.symm)).trans hTop.symm⟩
  · rintro ⟨i,rfl⟩
    exact hRoots i
