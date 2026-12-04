-- Prove2me | solution 1 for ThreshRankBIS.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:43:01.944131+00:00
-- url     : https://prove2.me/submissions/7701d260-6235-4314-8e5f-2bc09255fce3

import Mathlib
import Definitions.hex_03.hex_6a.Def_ThreshRankBIS_closure
import Definitions.hex_69.hex_c5.Def_ThreshRankBIS_hardcoreZ
import Definitions.hex_c3.hex_c2.Def_ThreshRankBIS_thresholdRank
import Definitions.hex_a3.hex_c9.Def_ThreshRankBIS_SatisfiesEq7
import Definitions.hex_04.hex_35.Def_ThreshRankBIS_mWeight
import Theorems.hex_f5.hex_57.Thm_ThreshRankBIS_eq_13_14

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Basic

end ThreshRankBIS.Dev.Basic
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L4
open ThreshRankBIS ThreshRankBIS.Dev.Basic

theorem mem_nbhd {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    y ∈ nbhd E A ↔ ∃ x ∈ A, E x y = true := by simp [nbhd]

end ThreshRankBIS.Dev.L4
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Comb
open ThreshRankBIS ThreshRankBIS.Dev.Basic

theorem mem_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (x : Fin n) :
    x ∈ closure E A ↔ ∀ y, E x y = true → y ∈ nbhd E A := by
  simp only [closure, nbhd, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left,
    subset_iff]

theorem subset_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    A ⊆ closure E A := by
  intro x hx
  rw [mem_closure]
  intro y hy
  rw [L4.mem_nbhd]; exact ⟨x, hx, hy⟩

theorem nbhd_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    nbhd E (closure E A) = nbhd E A := by
  ext y
  rw [L4.mem_nbhd, L4.mem_nbhd]
  constructor
  · rintro ⟨x, hx, hE⟩
    exact (mem_closure E A x).1 hx y hE |> fun h => by rwa [L4.mem_nbhd] at h
  · rintro ⟨x, hx, hE⟩; exact ⟨x, subset_closure E A hx, hE⟩

theorem closure_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    closure E (closure E A) = closure E A := by
  ext x; rw [mem_closure, mem_closure, nbhd_closure]

end ThreshRankBIS.Dev.Comb
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Spec1
open ThreshRankBIS ThreshRankBIS.Dev.Basic
open scoped Classical

end ThreshRankBIS.Dev.Spec1
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Spec2
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Spec1
open scoped Classical

end ThreshRankBIS.Dev.Spec2
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L5
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Spec1 ThreshRankBIS.Dev.Comb
open scoped Classical

end ThreshRankBIS.Dev.L5
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L10
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Comb

def col {n : ℕ} (E : Fin n → Fin n → Bool) (y : Fin n) : Finset (Fin n) :=
  univ.filter (fun x => E x y = true)

def nbrX {n : ℕ} (E : Fin n → Fin n → Bool) (H : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun x => ∃ y ∈ H, E x y = true)

theorem mem_col {n : ℕ} (E : Fin n → Fin n → Bool) (y x : Fin n) : x ∈ col E y ↔ E x y = true := by
  simp [col]

theorem mem_nbrX {n : ℕ} (E : Fin n → Fin n → Bool) (H : Finset (Fin n)) (x : Fin n) :
    x ∈ nbrX E H ↔ ∃ y ∈ H, E x y = true := by simp [nbrX]

theorem nbrX_insert {n : ℕ} (E : Fin n → Fin n → Bool) (y : Fin n) (H : Finset (Fin n)) :
    nbrX E (insert y H) = nbrX E H ∪ col E y := by
  ext x; simp only [mem_nbrX, mem_union, mem_col, mem_insert]
  constructor
  · rintro ⟨z, hz | hz, hE⟩
    · subst hz; exact Or.inr hE
    · exact Or.inl ⟨z, hz, hE⟩
  · rintro (⟨z, hz, hE⟩ | hE)
    · exact ⟨z, Or.inr hz, hE⟩
    · exact ⟨y, Or.inl rfl, hE⟩

end ThreshRankBIS.Dev.L10
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L11
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Comb ThreshRankBIS.Dev.L10

noncomputable def decF {n : ℕ} (E : Fin n → Fin n → Bool) (ψ : ℝ)
    (F0 HX HY : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  let F1 := F0 ∪ nbhd E HX
  let S0 := univ.filter (fun x => (#(univ.filter (fun y => E x y = true) \ F1) : ℝ) ≤ ψ)
  let S := S0 \ nbrX E HY
  (S, F1 ∪ univ.filter (fun y => ψ < (#(col E y ∩ S) : ℝ)))

theorem theta_exists (s0 : ℝ) (hs0 : 0 < s0) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 16 ∧ 2 * θ * Real.log (Real.exp 1 * (1 + θ) / θ) ≤ s0 / 2 := by
  refine ⟨min (1/16) ((s0/20)^2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  set θ := min (1/16 : ℝ) ((s0/20)^2) with hθ
  have h0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have h16 : θ ≤ 1/16 := min_le_left _ _
  have hsq : Real.sqrt θ ≤ s0 / 20 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, min_le_right _ _⟩
  have hr : 0 < Real.sqrt θ := Real.sqrt_pos.2 h0
  have hr1 : Real.sqrt θ ≤ 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hrr : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt h0.le
  have hlog : Real.log (Real.exp 1 * (1 + θ) / θ) = 1 + Real.log (1+θ) - Real.log θ := by
    rw [Real.log_div (by positivity) h0.ne', Real.log_mul (Real.exp_pos 1).ne' (by positivity),
      Real.log_exp]
  have h1 : Real.log (1+θ) ≤ θ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+θ by positivity); linarith
  have h2 : - Real.log θ ≤ 2 / Real.sqrt θ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
    rw [Real.log_inv] at this
    have e : Real.log θ = 2 * Real.log (Real.sqrt θ) := by
      rw [Real.log_sqrt h0.le]; ring
    rw [e, div_eq_mul_inv]
    linarith
  have h3 : Real.log (Real.exp 1 * (1 + θ) / θ) ≤ 5 / Real.sqrt θ := by
    rw [hlog]
    have : (3:ℝ) ≤ 3 / Real.sqrt θ := by
      rw [le_div_iff₀ hr]; linarith
    have e : (5:ℝ) / Real.sqrt θ = 3 / Real.sqrt θ + 2 / Real.sqrt θ := by ring
    linarith
  have e : 2 * θ * (5 / Real.sqrt θ) = 10 * Real.sqrt θ := by
    field_simp
    nlinarith [hrr]
  calc 2 * θ * Real.log (Real.exp 1 * (1 + θ) / θ) ≤ 2 * θ * (5 / Real.sqrt θ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 10 * Real.sqrt θ := e
    _ ≤ s0 / 2 := by linarith

/-- maximal-size selection with a potential inequality -/
theorem exists_max_sel {n : ℕ} (U : Finset (Fin n)) (ψ : ℝ) (f : Finset (Fin n) → ℕ)
    (h0 : f ∅ = 0 ∨ True) :
    ∃ H : Finset (Fin n), H ⊆ U ∧ ψ * #H ≤ f H ∧
      ∀ x ∈ U, x ∉ H → ¬ ψ * (#H + 1) ≤ f (insert x H) := by
  classical
  set C := U.powerset.filter (fun H => ψ * #H ≤ f H) with hC
  have hne : C.Nonempty := ⟨∅, by simp [hC]⟩
  obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image C (fun H => #H) hne
  rw [hC, mem_filter, mem_powerset] at hH
  refine ⟨H, hH.1, hH.2, fun x hx hxH h => ?_⟩
  have : insert x H ∈ C := by
    rw [hC, mem_filter, mem_powerset]
    refine ⟨insert_subset hx hH.1, ?_⟩
    rw [card_insert_of_notMem hxH]; push_cast; exact h
  have := hmax _ this
  rw [card_insert_of_notMem hxH] at this
  omega

theorem nbhd_insert {n : ℕ} (E : Fin n → Fin n → Bool) (x : Fin n) (H : Finset (Fin n)) :
    nbhd E (insert x H) = univ.filter (fun y => E x y = true) ∪ nbhd E H := by
  ext y
  simp only [Dev.L4.mem_nbhd, mem_union, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨z, rfl | hz, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, h⟩
  · rintro (h | ⟨z, hz, h⟩)
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨z, Or.inr hz, h⟩

/-- edge counting between a left set and a right set -/
theorem ecount {n : ℕ} (E : Fin n → Fin n → Bool) (S T : Finset (Fin n)) :
    ∑ x ∈ S, #(univ.filter (fun y => E x y = true) ∩ T) = ∑ y ∈ T, #(col E y ∩ S) := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T)
    (fun x y => E x y = true)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  have e1 : ∀ x, univ.filter (fun y => E x y = true) ∩ T = T.filter (fun y => E x y = true) := by
    intro x; ext y; simp [and_comm]
  have e2 : ∀ y, col E y ∩ S = S.filter (fun x => E x y = true) := by
    intro y; ext x; simp [col, and_comm]
  simp only [e1, e2]
  exact this

theorem refine_exists {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (hd : 1 ≤ d)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ 1/16) (A F0 : Finset (Fin n)) (hA : IsClosedLeft E A)
    (t h : ℕ) (hdef : deficit E A = t) (hF0 : F0 ⊆ nbhd E A) (hh : #(nbhd E A \ F0) ≤ h) :
    ∃ HX HY : Finset (Fin n), (#HX : ℝ) ≤ h / (θ * d / 4) ∧ (#HY : ℝ) ≤ 2 * t / (θ * d / 4) ∧
      A ⊆ (decF E (θ * d / 4) F0 HX HY).1 ∧ (decF E (θ * d / 4) F0 HX HY).2 ⊆ nbhd E A ∧
      (#(decF E (θ * d / 4) F0 HX HY).1 : ℝ) - #(decF E (θ * d / 4) F0 HX HY).2 ≤ θ * t := by
  classical
  set ψ := θ * d / 4 with hψ
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hψ0 : 0 < ψ := by positivity
  have hψd : ψ ≤ d / 64 := by
    rw [hψ]; nlinarith
  set W := nbhd E A with hW
  set row : Fin n → Finset (Fin n) := fun x => univ.filter (fun y => E x y = true) with hrow
  have hrowc : ∀ x, #(row x) = d := fun x => hreg.1 x
  have hcolc : ∀ y, #(col E y) = d := fun y => hreg.2 y
  have hrowW : ∀ x ∈ A, row x ⊆ W := by
    intro x hx y hy
    rw [hW, Dev.L4.mem_nbhd]; exact ⟨x, hx, (mem_filter.1 hy).2⟩
  have hcl : closure E A = A := hA
  have hWA : #W = #A + t := by
    unfold deficit at hdef; rw [hcl, ← hW] at hdef; omega
  -- first refinement
  obtain ⟨HX, hHXA, hHX1, hHX2⟩ := exists_max_sel A ψ (fun H => #(nbhd E H \ F0)) (Or.inr trivial)
  set F1 := F0 ∪ nbhd E HX with hF1
  have hHXW : nbhd E HX ⊆ W := by
    intro y hy
    rw [Dev.L4.mem_nbhd] at hy
    obtain ⟨x, hx, hE⟩ := hy
    rw [hW, Dev.L4.mem_nbhd]; exact ⟨x, hHXA hx, hE⟩
  have hF1W : F1 ⊆ W := union_subset hF0 hHXW
  have hHXc : (#HX : ℝ) ≤ h / ψ := by
    rw [le_div_iff₀ hψ0, mul_comm]
    refine hHX1.trans ?_
    exact_mod_cast le_trans (card_le_card (sdiff_subset_sdiff hHXW (Subset.refl F0))) hh
  have hF1x : ∀ x ∈ A, (#(row x \ F1) : ℝ) ≤ ψ := by
    intro x hx
    by_cases hxH : x ∈ HX
    · have : row x \ F1 = ∅ := by
        rw [sdiff_eq_empty_iff_subset]
        intro y hy
        refine mem_union_right _ ?_
        rw [Dev.L4.mem_nbhd]; exact ⟨x, hxH, (mem_filter.1 hy).2⟩
      rw [this]; simpa using hψ0.le
    · by_contra hc
      push Not at hc
      apply hHX2 x hx hxH
      have e : nbhd E (insert x HX) \ F0 = (nbhd E HX \ F0) ∪ (row x \ F1) := by
        rw [nbhd_insert]
        ext y
        simp only [hF1, hrow, mem_sdiff, mem_union]
        tauto
      have hdis : Disjoint (nbhd E HX \ F0) (row x \ F1) := by
        rw [disjoint_left]; intro y hy hy'
        rw [mem_sdiff] at hy hy'
        exact hy'.2 (mem_union_right _ hy.1)
      show ψ * (#HX + 1) ≤ (#(nbhd E (insert x HX) \ F0) : ℝ)
      rw [e, card_union_of_disjoint hdis]
      push_cast
      nlinarith [hHX1]
  set S0 := univ.filter (fun x => (#(row x \ F1) : ℝ) ≤ ψ) with hS0
  have hAS0 : A ⊆ S0 := fun x hx => by
    rw [hS0, mem_filter]; exact ⟨mem_univ _, hF1x x hx⟩
  -- edges from outside A into W
  have heW : ∑ x ∈ (univ \ A), #(row x ∩ W) = d * t := by
    have h1 : ∑ x : Fin n, #(row x ∩ W) = d * #W := by
      rw [show (∑ x : Fin n, #(row x ∩ W)) = ∑ y ∈ W, #(col E y ∩ univ) from ecount E univ W]
      simp [hcolc, mul_comm]
    have h2 : ∑ x ∈ A, #(row x ∩ W) = d * #A := by
      rw [sum_congr rfl (fun x hx => by rw [inter_eq_left.2 (hrowW x hx), hrowc])]
      simp [mul_comm]
    have h3 := sum_sdiff (f := fun x => #(row x ∩ W)) (subset_univ A)
    rw [h1, h2, hWA, Nat.mul_add] at h3
    omega
  have hex : #(S0 \ A) ≤ 2 * t := by
    have h1 : ∀ x ∈ S0 \ A, d ≤ 2 * #(row x ∩ W) := by
      intro x hx
      rw [mem_sdiff, hS0, mem_filter] at hx
      have h2 : #(row x \ W) ≤ #(row x \ F1) := card_le_card (sdiff_subset_sdiff (Subset.refl _) hF1W)
      have h3 : (#(row x \ W) : ℝ) ≤ d / 64 :=
        (Nat.cast_le.2 h2).trans (hx.1.2.trans hψd)
      have h4 := card_sdiff_add_card_inter (row x) W
      rw [hrowc] at h4
      have : (d:ℝ) ≤ 2 * #(row x ∩ W) := by
        have h5 : (#(row x \ W) : ℝ) + #(row x ∩ W) = d := by exact_mod_cast h4
        linarith
      exact_mod_cast this
    have h2 : #(S0 \ A) * d ≤ 2 * (d * t) := by
      calc #(S0 \ A) * d = ∑ x ∈ S0 \ A, d := by simp
        _ ≤ ∑ x ∈ S0 \ A, 2 * #(row x ∩ W) := sum_le_sum h1
        _ = 2 * ∑ x ∈ S0 \ A, #(row x ∩ W) := by rw [mul_sum]
        _ ≤ 2 * ∑ x ∈ univ \ A, #(row x ∩ W) := by
            exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)))
        _ = 2 * (d * t) := by rw [heW]
    have : d * #(S0 \ A) ≤ d * (2 * t) := by
      calc d * #(S0 \ A) = #(S0 \ A) * d := mul_comm _ _
        _ ≤ 2 * (d * t) := h2
        _ = d * (2 * t) := by ring
    exact Nat.le_of_mul_le_mul_left this hd
  -- second refinement
  obtain ⟨HY, hHYU, hHY1, hHY2⟩ := exists_max_sel (univ \ W) ψ (fun H => #(S0 ∩ nbrX E H))
    (Or.inr trivial)
  set S := S0 \ nbrX E HY with hS
  have hANY : Disjoint A (nbrX E HY) := by
    rw [disjoint_left]; intro x hx hx'
    rw [mem_nbrX] at hx'
    obtain ⟨y, hy, hE⟩ := hx'
    have := hHYU hy
    rw [mem_sdiff] at this
    exact this.2 (hrowW x hx (by simp [hrow, hE]))
  have hAS : A ⊆ S := fun x hx => by
    rw [hS, mem_sdiff]; exact ⟨hAS0 hx, disjoint_left.1 hANY hx⟩
  have hHYc : (#HY : ℝ) ≤ 2 * t / ψ := by
    rw [le_div_iff₀ hψ0, mul_comm]
    refine hHY1.trans ?_
    have : #(S0 ∩ nbrX E HY) ≤ 2 * t := by
      refine le_trans (card_le_card ?_) hex
      intro x hx
      rw [mem_inter] at hx
      rw [mem_sdiff]
      exact ⟨hx.1, fun hxA => disjoint_left.1 hANY hxA hx.2⟩
    exact_mod_cast this
  have hSy : ∀ y, y ∉ W → (#(col E y ∩ S) : ℝ) ≤ ψ := by
    intro y hy
    by_cases hyH : y ∈ HY
    · have : col E y ∩ S = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_inter, mem_col, hS, mem_sdiff, mem_nbrX] at hx
        exact hx.2.2 ⟨y, hyH, hx.1⟩
      rw [this]; simpa using hψ0.le
    · by_contra hc
      push Not at hc
      apply hHY2 y (by simp [hy]) hyH
      have e : S0 ∩ nbrX E (insert y HY) = (S0 ∩ nbrX E HY) ∪ (col E y ∩ S) := by
        rw [nbrX_insert]
        ext x
        simp only [hS, mem_inter, mem_union, mem_sdiff]
        tauto
      have hdis : Disjoint (S0 ∩ nbrX E HY) (col E y ∩ S) := by
        rw [disjoint_left]; intro x hx hx'
        rw [mem_inter] at hx hx'
        rw [hS, mem_sdiff] at hx'
        exact hx'.2.2 hx.2
      show ψ * (#HY + 1) ≤ (#(S0 ∩ nbrX E (insert y HY)) : ℝ)
      rw [e, card_union_of_disjoint hdis]
      push_cast
      nlinarith [hHY1]
  set F := F1 ∪ univ.filter (fun y => ψ < (#(col E y ∩ S) : ℝ)) with hF
  have hFW : F ⊆ W := by
    refine union_subset hF1W (fun y hy => ?_)
    by_contra hyW
    exact absurd (mem_filter.1 hy).2 (not_lt.2 (hSy y hyW))
  have hdec : decF E ψ F0 HX HY = (S, F) := rfl
  refine ⟨HX, HY, hHXc, hHYc, ?_, ?_, ?_⟩
  · rw [hdec]; exact hAS
  · rw [hdec]; exact hFW
  rw [hdec]
  show (#S : ℝ) - #F ≤ θ * t
  -- edge counting identity
  have hSF : d * #S = ∑ x ∈ S, #(row x ∩ F) + ∑ x ∈ S, #(row x \ F) := by
    rw [← sum_add_distrib, sum_congr rfl (fun x _ => by rw [add_comm, card_sdiff_add_card_inter, hrowc])]
    simp [mul_comm]
  have hFF : d * #F = ∑ x ∈ S, #(row x ∩ F) + ∑ x ∈ univ \ S, #(row x ∩ F) := by
    have h1 : ∑ x : Fin n, #(row x ∩ F) = d * #F := by
      rw [show (∑ x : Fin n, #(row x ∩ F)) = ∑ y ∈ F, #(col E y ∩ univ) from ecount E univ F]
      simp [hcolc, mul_comm]
    rw [← h1, add_comm, sum_sdiff (subset_univ S)]
  have hsplit : ∀ x, #(row x \ F) = #(row x ∩ (W \ F)) + #(row x \ W) := by
    intro x
    rw [← card_union_of_disjoint]
    · congr 1
      ext y
      simp only [mem_sdiff, mem_union, mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hy : y ∈ W
        · exact Or.inl ⟨h1, hy, h2⟩
        · exact Or.inr ⟨h1, hy⟩
      · rintro (⟨h1, _, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, fun h => h2 (hFW h)⟩
    · rw [disjoint_left]; intro y hy hy'
      rw [mem_inter, mem_sdiff] at hy
      rw [mem_sdiff] at hy'
      exact hy'.2 hy.2.1
  have hB1 : (∑ x ∈ S, (#(row x ∩ (W \ F)) : ℝ)) ≤ ψ * #(W \ F) := by
    have : ∑ x ∈ S, #(row x ∩ (W \ F)) = ∑ y ∈ W \ F, #(col E y ∩ S) := ecount E S (W \ F)
    have h2 : (∑ x ∈ S, (#(row x ∩ (W \ F)) : ℝ)) = ∑ y ∈ W \ F, (#(col E y ∩ S) : ℝ) := by
      exact_mod_cast this
    rw [h2]
    calc ∑ y ∈ W \ F, (#(col E y ∩ S) : ℝ) ≤ ∑ y ∈ W \ F, ψ := by
          refine sum_le_sum fun y hy => ?_
          rw [mem_sdiff] at hy
          by_contra hc
          exact hy.2 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, not_le.1 hc⟩))
      _ = ψ * #(W \ F) := by simp [mul_comm]
  have hB2 : (∑ x ∈ S, (#(row x \ W) : ℝ)) ≤ ψ * #(S \ A) := by
    have h0 : ∑ x ∈ S \ A, (#(row x \ W) : ℝ) = ∑ x ∈ S, (#(row x \ W) : ℝ) := by
      refine sum_subset sdiff_subset (fun x hx hx' => ?_)
      have hxA : x ∈ A := by
        by_contra hc; exact hx' (mem_sdiff.2 ⟨hx, hc⟩)
      have : row x \ W = ∅ := sdiff_eq_empty_iff_subset.2 (hrowW x hxA)
      simp [this]
    rw [← h0]
    calc ∑ x ∈ S \ A, (#(row x \ W) : ℝ) ≤ ∑ x ∈ S \ A, ψ := by
          refine sum_le_sum fun x hx => ?_
          have hxS : x ∈ S0 := (mem_sdiff.1 (mem_sdiff.1 hx).1).1
          have h2 : #(row x \ W) ≤ #(row x \ F1) := card_le_card (sdiff_subset_sdiff (Subset.refl _) hF1W)
          exact (Nat.cast_le.2 h2).trans (mem_filter.1 hxS).2
      _ = ψ * #(S \ A) := by simp [mul_comm]
  have hSAc : (#(S \ A) : ℝ) = #S - #A := by
    rw [card_sdiff_of_subset hAS, Nat.cast_sub (card_le_card hAS)]
  have hWFc : (#(W \ F) : ℝ) = #A + t - #F := by
    rw [card_sdiff_of_subset hFW, Nat.cast_sub (card_le_card hFW), hWA]; push_cast; ring
  have hkey : (d:ℝ) * (#S - #F) ≤ ψ * (t + (#S - #F)) := by
    have h1 : (d:ℝ) * #S - d * #F =
        (∑ x ∈ S, (#(row x \ F) : ℝ)) - ∑ x ∈ univ \ S, (#(row x ∩ F) : ℝ) := by
      have a : (d:ℝ) * #S = ∑ x ∈ S, (#(row x ∩ F) : ℝ) + ∑ x ∈ S, (#(row x \ F) : ℝ) := by
        exact_mod_cast hSF
      have b : (d:ℝ) * #F = ∑ x ∈ S, (#(row x ∩ F) : ℝ) + ∑ x ∈ univ \ S, (#(row x ∩ F) : ℝ) := by
        exact_mod_cast hFF
      rw [a, b]; ring
    have h2 : 0 ≤ ∑ x ∈ univ \ S, (#(row x ∩ F) : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have h3 : (∑ x ∈ S, (#(row x \ F) : ℝ)) =
        (∑ x ∈ S, (#(row x ∩ (W \ F)) : ℝ)) + ∑ x ∈ S, (#(row x \ W) : ℝ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun x _ => by exact_mod_cast hsplit x)
    have h4 : ψ * #(W \ F) + ψ * #(S \ A) = ψ * (t + (#S - #F)) := by
      rw [hSAc, hWFc]; ring
    rw [mul_sub]
    linarith
  by_contra hc
  push Not at hc
  have hx : 0 < (#S:ℝ) - #F := lt_of_le_of_lt (by positivity) hc
  set X := (#S:ℝ) - #F
  have h5 : ψ ≤ θ * (d - ψ) := by
    have : θ * ψ ≤ θ * (d / 64) := mul_le_mul_of_nonneg_left hψd hθ0.le
    have e : ψ = θ * d / 4 := hψ
    nlinarith [mul_pos hθ0 hd0]
  have h6 : (d - ψ) * X ≤ ψ * t := by linarith
  have h7 : 0 < (d:ℝ) - ψ := by linarith
  have h8 : (d - ψ) * (θ * t) < (d - ψ) * X := mul_lt_mul_of_pos_left hc h7
  have h9 : ψ * t ≤ θ * (d - ψ) * t := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)
  nlinarith

theorem weight_bound {n : ℕ} (E : Fin n → Fin n → Bool) (θ lam0 : ℝ) (hθ0 : 0 < θ)
    (hθ : θ ≤ 1/16) (hlam0 : 0 < lam0)
    (hθs : 2 * θ * Real.log (Real.exp 1 * (1 + θ) / θ) ≤ Real.log (1 + lam0) / 2)
    (t : ℕ) (ht : 1 ≤ t) (S F : Finset (Fin n)) (hSF : (#S : ℝ) - #F ≤ θ * t)
    (w : ℕ) (lam : ℝ) (hlam : lam0 ≤ lam) :
    ((1 + lam) ^ w)⁻¹ *
        ∑ B ∈ (Hwt E w t).filter (fun B => closure E B ⊆ S ∧ F ⊆ nbhd E B), lam ^ #B ≤
      (1 + lam) ^ (-(θ * t)) := by
  classical
  have hlp : 0 < lam := lt_of_lt_of_le hlam0 hlam
  set q := 1 + lam with hq
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  set 𝓑 := (Hwt E w t).filter (fun B => closure E B ⊆ S ∧ F ⊆ nbhd E B) with h𝓑
  rw [inv_mul_le_iff₀ (by positivity), ← Real.rpow_natCast q w, ← Real.rpow_add hq0]
  have hpow : ∀ U : Finset (Fin n), ∑ B ∈ U.powerset, lam ^ #B = q ^ #U := by
    intro U
    have := Finset.sum_pow_mul_eq_add_pow lam 1 U
    simp only [one_pow, mul_one] at this
    rw [this, hq, add_comm]
  have hmem : ∀ B ∈ 𝓑, #(nbhd E B) = w ∧ (#(closure E B) : ℤ) = (w:ℤ) - t ∧
      closure E B ⊆ S ∧ F ⊆ nbhd E B := by
    intro B hB
    rw [h𝓑, mem_filter, Hwt, mem_filter] at hB
    exact ⟨by exact_mod_cast hB.1.2.1, hB.1.2.2, hB.2⟩
  by_cases hcase : (#S : ℝ) ≤ w - θ * t
  · have h1 : ∑ B ∈ 𝓑, lam ^ #B ≤ q ^ #S := by
      rw [← hpow S]
      refine sum_le_sum_of_subset_of_nonneg (fun B hB => ?_) (fun _ _ _ => by positivity)
      rw [mem_powerset]
      exact (Dev.Comb.subset_closure E B).trans (hmem B hB).2.2.1
    refine h1.trans ?_
    rw [← Real.rpow_natCast q #S]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  push Not at hcase
  rcases 𝓑.eq_empty_or_nonempty with he | ⟨Bs, hBs⟩
  · rw [he, sum_empty]; positivity
  obtain ⟨hw1, hc1, hS1, hF1⟩ := hmem Bs hBs
  set As := closure E Bs with hAs
  set Ws := nbhd E Bs with hWs
  have hAscl : closure E As = As := Dev.Comb.closure_closure E Bs
  have hNAs : nbhd E As = Ws := Dev.Comb.nbhd_closure E Bs
  have hAsR : (#As : ℝ) = (w:ℝ) - t := by exact_mod_cast hc1
  have hWF : (#(Ws \ F) : ℝ) ≤ 2 * θ * t := by
    rw [card_sdiff_of_subset hF1, Nat.cast_sub (card_le_card hF1), hw1]; linarith
  have hSA : (#(S \ As) : ℝ) ≤ (1 + θ) * t := by
    have hFw : (#F : ℝ) ≤ w := by
      rw [← hw1]; exact_mod_cast card_le_card hF1
    rw [card_sdiff_of_subset hS1, Nat.cast_sub (card_le_card hS1), hAsR]; linarith
  set C := 𝓑.image (fun B => closure E B) with hC
  have hsum : ∑ B ∈ 𝓑, lam ^ #B ≤ #C * q ^ ((w:ℝ) - t) := by
    rw [← sum_fiberwise_of_maps_to (g := fun B => closure E B) (t := C)
      (fun B hB => mem_image_of_mem _ hB)]
    have : ∀ A ∈ C, ∑ B ∈ 𝓑.filter (fun B => closure E B = A), lam ^ #B ≤ q ^ ((w:ℝ) - t) := by
      intro A hA
      rw [hC, mem_image] at hA
      obtain ⟨B0, hB0, rfl⟩ := hA
      have hcard : (#(closure E B0) : ℝ) = (w:ℝ) - t := by exact_mod_cast (hmem B0 hB0).2.1
      rw [← hcard, Real.rpow_natCast, ← hpow]
      refine sum_le_sum_of_subset_of_nonneg (fun B hB => ?_) (fun _ _ _ => by positivity)
      rw [mem_filter] at hB
      rw [mem_powerset, ← hB.2]
      exact Dev.Comb.subset_closure E B
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  set m := ⌊2 * θ * t⌋₊ with hm
  set Ds := (S \ As).powerset.filter (fun D => #D ≤ m) with hDs
  have hCsub : C ⊆ ((Ws \ F).powerset ×ˢ Ds).image
      (fun p => univ.filter (fun x => nbhd E {x} ⊆ (Ws \ p.1) ∪ nbhd E p.2)) := by
    intro A hA
    rw [hC, mem_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨hw2, hc2, hS2, hF2⟩ := hmem B hB
    set A := closure E B with hAdef
    have hNA : nbhd E A = nbhd E B := Dev.Comb.nbhd_closure E B
    set W := nbhd E B with hWdef
    set Ed := Ws \ W with hEd
    have hch : ∀ y ∈ W \ Ws, ∃ x ∈ A, E x y = true := by
      intro y hy
      rw [← Dev.L4.mem_nbhd, hNA]; exact (mem_sdiff.1 hy).1
    choose f hfA hfE using hch
    set D := (W \ Ws).attach.image (fun y => f y.1 y.2) with hD
    have hDA : D ⊆ A := by
      intro x hx
      rw [hD, mem_image] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact hfA _ _
    have hDS : D ⊆ S \ As := by
      intro x hx
      rw [mem_sdiff]
      refine ⟨hS2 (hDA hx), fun hxs => ?_⟩
      rw [hD, mem_image] at hx
      obtain ⟨y, _, rfl⟩ := hx
      have : y.1 ∈ nbhd E As := by
        rw [Dev.L4.mem_nbhd]; exact ⟨_, hxs, hfE _ _⟩
      rw [hNAs] at this
      exact (mem_sdiff.1 y.2).2 this
    have hEdF : Ed ⊆ Ws \ F := sdiff_subset_sdiff (Subset.refl _) hF2
    have hDc : #D ≤ m := by
      have h1 : #D ≤ #(W \ Ws) := card_image_le.trans (by rw [card_attach])
      have h2 : #(W \ Ws) = #Ed := by
        have a := card_sdiff_add_card_inter W Ws
        have b := card_sdiff_add_card_inter Ws W
        rw [inter_comm] at b
        rw [hEd]; omega
      refine Nat.le_floor ?_
      have : (#D : ℝ) ≤ #(Ws \ F) := by
        exact_mod_cast h1.trans (h2 ▸ card_le_card hEdF)
      exact this.trans hWF
    have hWeq : (Ws \ Ed) ∪ nbhd E D = W := by
      ext y
      rw [mem_union, mem_sdiff, hEd, mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · by_contra hc; exact h2 ⟨h1, hc⟩
        · rw [← hNA]
          rw [Dev.L4.mem_nbhd] at h ⊢
          obtain ⟨x, hx, hE⟩ := h
          exact ⟨x, hDA hx, hE⟩
      · intro hy
        by_cases h : y ∈ Ws
        · exact Or.inl ⟨h, fun h' => h'.2 hy⟩
        · right
          rw [Dev.L4.mem_nbhd]
          have hy' : y ∈ W \ Ws := mem_sdiff.2 ⟨hy, h⟩
          exact ⟨f y hy', mem_image.2 ⟨⟨y, hy'⟩, mem_attach _ _, rfl⟩, hfE y hy'⟩
    rw [mem_image]
    refine ⟨(Ed, D), ?_, ?_⟩
    · rw [mem_product, mem_powerset, hDs, mem_filter, mem_powerset]
      exact ⟨hEdF, hDS, hDc⟩
    · show univ.filter (fun x => nbhd E {x} ⊆ (Ws \ Ed) ∪ nbhd E D) = A
      rw [hWeq, hAdef]; rfl
  have hCcard : (#C : ℝ) ≤ q ^ ((t:ℝ)/2) := by
    have h1 : #C ≤ 2 ^ #(Ws \ F) * #Ds := by
      refine (card_le_card hCsub).trans (card_image_le.trans ?_)
      rw [card_product, card_powerset]
    set k := #(S \ As) with hk
    have h2 : #Ds ≤ ∑ j ∈ range (min k m + 1), k.choose j := by
      have : Ds ⊆ (range (min k m + 1)).biUnion (fun j => (S \ As).powersetCard j) := by
        intro D hD
        rw [hDs, mem_filter, mem_powerset] at hD
        rw [mem_biUnion]
        refine ⟨#D, ?_, mem_powersetCard.2 ⟨hD.1, rfl⟩⟩
        have := card_le_card hD.1
        rw [mem_range]; omega
      refine (card_le_card this).trans (card_biUnion_le.trans (le_of_eq ?_))
      exact sum_congr rfl (fun j _ => by rw [card_powersetCard])
    have h2θ : 0 < 2 * θ * (t:ℝ) := by positivity
    have h3 := ThreshRankBIS.eq_13_14.2 k ((1+θ) * t) (2 * θ * t) hSA h2θ
      (mul_le_mul_of_nonneg_right (by linarith) ht0.le)
    have e1 : Real.exp 1 * ((1 + θ) * t) / (2 * θ * t) = Real.exp 1 * (1+θ) / (2*θ) := by
      field_simp
    rw [e1, ← hm] at h3
    have h4 : (#Ds : ℝ) ≤ Real.exp (2 * θ * t * Real.log (Real.exp 1 * (1+θ) / (2*θ))) := by
      refine le_trans ?_ h3
      exact_mod_cast h2
    have h5 : ((2:ℝ) ^ #(Ws \ F)) ≤ Real.exp (2 * θ * t * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right hWF (Real.log_nonneg one_le_two)
    have h6 : (#C : ℝ) ≤ (2:ℝ) ^ #(Ws \ F) * #Ds := by exact_mod_cast h1
    refine h6.trans ((mul_le_mul h5 h4 (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.rpow_def_of_pos hq0, Real.exp_le_exp]
    have e2 : Real.log 2 + Real.log (Real.exp 1 * (1+θ) / (2*θ)) =
        Real.log (Real.exp 1 * (1+θ) / θ) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      congr 1
      field_simp
    have h7 : Real.log (1 + lam0) ≤ Real.log q := Real.log_le_log (by linarith) (by linarith)
    have h8 : (2 * θ * Real.log (Real.exp 1 * (1 + θ) / θ)) * t ≤ (Real.log q / 2) * t :=
      mul_le_mul_of_nonneg_right (hθs.trans (by linarith)) ht0.le
    rw [← e2] at h8
    nlinarith [h8]
  refine hsum.trans ?_
  refine (mul_le_mul_of_nonneg_right hCcard (Real.rpow_nonneg hq0.le _)).trans ?_
  rw [← Real.rpow_add hq0]
  refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
  have : θ * t ≤ t / 2 := by nlinarith
  linarith

end ThreshRankBIS.Dev.L11

open ThreshRankBIS ThreshRankBIS.Dev.L11 in
theorem ThreshRankBIS.chk_lemma_11 (lam0 : ℝ) (hlam0 : 0 < lam0) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 16 ∧
      ∀ {n d : ℕ} (E : Fin n → Fin n → Bool), IsRegular E d → 1 ≤ d → 0 < n →
      ∃ dec : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) →
          Finset (Fin n) × Finset (Fin n),
        ∀ (t h : ℕ), 1 ≤ t → ∀ F0 : Finset (Fin n),
        ∃ Pairs : Finset (Finset (Fin n) × Finset (Fin n)),
          (∀ p ∈ Pairs, (#p.1 : ℝ) - #p.2 ≤ θ * t) ∧
          (∀ A : Finset (Fin n), IsClosedLeft E A → deficit E A = t → F0 ⊆ nbhd E A →
            #(nbhd E A \ F0) ≤ h → ∃ p ∈ Pairs, A ⊆ p.1 ∧ p.2 ⊆ nbhd E A) ∧
          (∀ p ∈ Pairs, ∃ HX HY : Finset (Fin n),
            (#HX : ℝ) ≤ h / (θ * d / 4) ∧ (#HY : ℝ) ≤ 2 * t / (θ * d / 4) ∧
              dec F0 HX HY = p) ∧
          (∀ p ∈ Pairs, ∀ (w : ℕ) (lam : ℝ), lam0 ≤ lam →
            ((1 + lam) ^ w)⁻¹ *
                ∑ B ∈ (Hwt E w t).filter (fun B => closure E B ⊆ p.1 ∧ p.2 ⊆ nbhd E B),
                  lam ^ #B ≤
              (1 + lam) ^ (-(θ * t))) := by
  classical
  obtain ⟨θ, hθ0, hθ, hθs⟩ := theta_exists (Real.log (1 + lam0)) (Real.log_pos (by linarith))
  refine ⟨θ, hθ0, hθ, fun {n d} E hreg hd _ => ⟨decF E (θ * d / 4), fun t h ht F0 => ?_⟩⟩
  refine ⟨(((univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Finset (Fin n)))).filter
      (fun q => (#q.1 : ℝ) ≤ h / (θ * d / 4) ∧ (#q.2 : ℝ) ≤ 2 * t / (θ * d / 4) ∧
        (#(decF E (θ * d / 4) F0 q.1 q.2).1 : ℝ) - #(decF E (θ * d / 4) F0 q.1 q.2).2 ≤ θ * t)).image
      (fun q => decF E (θ * d / 4) F0 q.1 q.2), ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (mem_filter.1 hq).2.2.2
  · intro A hA hdef hF0 hh
    obtain ⟨HX, HY, h1, h2, h3, h4, h5⟩ := refine_exists E hreg hd θ hθ0 hθ A F0 hA t h hdef hF0 hh
    refine ⟨_, mem_image.2 ⟨(HX, HY), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩,
      h1, h2, h5⟩, rfl⟩, h3, h4⟩
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q.1, q.2, (mem_filter.1 hq).2.1, (mem_filter.1 hq).2.2.1, rfl⟩
  · intro p hp w lam hlam
    have hp1 : (#p.1 : ℝ) - #p.2 ≤ θ * t := by
      rw [mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact (mem_filter.1 hq).2.2.2
    exact weight_bound E θ lam0 hθ0 hθ hlam0 hθs t ht p.1 p.2 hp1 w lam hlam
end

theorem solution : type_of% @ThreshRankBIS.chk_lemma_11 := @ThreshRankBIS.chk_lemma_11
