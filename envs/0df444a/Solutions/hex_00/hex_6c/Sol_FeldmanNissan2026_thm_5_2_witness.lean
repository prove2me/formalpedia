-- Prove2me | solution 1 for FeldmanNissan2026.thm_5_2_witness
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:07:43.700854+00:00
-- url     : https://prove2.me/submissions/774766b4-3f1e-4a09-a860-426bf65fe86b

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FNAux

open FeldmanNissan2026

/-- The class of a good: `0` for the copies of `A`, `1` for `B`, `2` for `C`. -/
def cls (g : Fin 25) : Fin 3 := if g.val < 5 then 0 else if g.val < 10 then 1 else 2

/-- Integer coordinates `(p, q)` of the value `p + q√79` of a good of class `k` for agent `i`. -/
def pc (i : Fin 6) (k : Fin 3) : ℤ × ℤ :=
  if k = 0 then (if i.val < 3 then (-8, 1) else (36, -4))
  else if k = 1 then (if i.val < 3 then (36, -4) else (-8, 1))
  else (1, 0)

theorem v_eq (i : Fin 6) (g : Fin 25) :
    vTwoTypes i g = ((pc i (cls g)).1 : ℝ) + ((pc i (cls g)).2 : ℝ) * Real.sqrt 79 := by
  unfold vTwoTypes pc cls tTwo
  by_cases h1 : g.val < 5
  · by_cases h3 : i.val < 3
    · simp only [h1, h3, if_true]; push_cast; ring
    · simp only [h1, h3, if_true, if_false]; push_cast; ring
  · by_cases h2 : g.val < 10
    · by_cases h3 : i.val < 3
      · simp [h1, h2, h3]; ring
      · simp [h1, h2, h3]; ring
    · simp [h1, h2]

/-- Number of goods of class `k` in a bundle. -/
def cnt (C : Finset (Fin 25)) (k : Fin 3) : ℕ := (C.filter (fun g => cls g = k)).card

/-- Rational part of the value of a bundle with class counts `c0, c1, c2`. -/
def Pc (i : Fin 6) (c0 c1 c2 : ℕ) : ℤ :=
  c0 * (pc i 0).1 + c1 * (pc i 1).1 + c2 * (pc i 2).1

/-- `√79`-part of the value of a bundle with class counts `c0, c1, c2`. -/
def Qc (i : Fin 6) (c0 c1 c2 : ℕ) : ℤ :=
  c0 * (pc i 0).2 + c1 * (pc i 1).2 + c2 * (pc i 2).2

theorem sum_cls (C : Finset (Fin 25)) (F : Fin 3 → ℝ) :
    ∑ g ∈ C, F (cls g) = cnt C 0 * F 0 + cnt C 1 * F 1 + cnt C 2 * F 2 := by
  rw [← Finset.sum_fiberwise C cls, Fin.sum_univ_three]
  have h : ∀ k : Fin 3, ∑ g ∈ C.filter (fun g => cls g = k), F (cls g) = cnt C k * F k := by
    intro k
    rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.1 hg).2]),
      Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h 0, h 1, h 2]

theorem val_eq (i : Fin 6) (C : Finset (Fin 25)) :
    val (vTwoTypes i) C = (Pc i (cnt C 0) (cnt C 1) (cnt C 2) : ℝ) +
      (Qc i (cnt C 0) (cnt C 1) (cnt C 2) : ℝ) * Real.sqrt 79 := by
  unfold val
  rw [Finset.sum_congr rfl (fun g _ => v_eq i g)]
  rw [sum_cls C (fun k => ((pc i k).1 : ℝ) + ((pc i k).2 : ℝ) * Real.sqrt 79)]
  unfold Pc Qc
  push_cast
  ring

/-- A decidable criterion for `0 ≤ p + q√79`. -/
@[reducible] def ok (p q : ℤ) : Prop :=
  (0 ≤ p ∧ 0 ≤ q) ∨ (0 ≤ p ∧ 79 * q ^ 2 ≤ p ^ 2) ∨ (0 ≤ q ∧ p ^ 2 ≤ 79 * q ^ 2)

theorem ok_sound {p q : ℤ} (h : ok p q) : 0 ≤ (p : ℝ) + (q : ℝ) * Real.sqrt 79 := by
  have hs0 : 0 ≤ Real.sqrt 79 := Real.sqrt_nonneg _
  have e : ((q : ℝ) * Real.sqrt 79) ^ 2 = 79 * (q : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rcases h with ⟨hp, hq⟩ | ⟨hp, hpq⟩ | ⟨hq, hpq⟩
  · have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
    have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  · have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
    have hpq' : 79 * (q : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by exact_mod_cast hpq
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_pos (by linarith : 0 < -((q : ℝ) * Real.sqrt 79) - p)
      (by linarith : 0 < -((q : ℝ) * Real.sqrt 79) + p)]
  · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    have hpq' : (p : ℝ) ^ 2 ≤ 79 * (q : ℝ) ^ 2 := by exact_mod_cast hpq
    have hy : 0 ≤ (q : ℝ) * Real.sqrt 79 := mul_nonneg hq' hs0
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_pos (by linarith : 0 < -(p : ℝ) - (q : ℝ) * Real.sqrt 79)
      (by linarith : 0 < -(p : ℝ) + (q : ℝ) * Real.sqrt 79)]

/-- Decidable certificate for `t · v_i(C) ≤ v_i(X_i)` in terms of class counts:
`x0 x1 x2` are the counts of `X_i` and `c0 c1 c2` those of `C`. -/
@[reducible] def chkc (i : Fin 6) (x0 x1 x2 c0 c1 c2 : ℕ) : Prop :=
  ok (4 * Pc i x0 x1 x2 + 5 * Pc i c0 c1 c2 - 79 * Qc i c0 c1 c2)
    (4 * Qc i x0 x1 x2 - Pc i c0 c1 c2 + 5 * Qc i c0 c1 c2)

theorem chkc_sound {i : Fin 6} {Xi C : Finset (Fin 25)}
    (h : chkc i (cnt Xi 0) (cnt Xi 1) (cnt Xi 2) (cnt C 0) (cnt C 1) (cnt C 2)) :
    tTwo * val (vTwoTypes i) C ≤ val (vTwoTypes i) Xi := by
  have hs : Real.sqrt 79 * Real.sqrt 79 = 79 := Real.mul_self_sqrt (by norm_num)
  have h0 := ok_sound h
  push_cast at h0
  have e : val (vTwoTypes i) Xi - tTwo * val (vTwoTypes i) C =
      ((4 * (Pc i (cnt Xi 0) (cnt Xi 1) (cnt Xi 2) : ℝ) +
          5 * (Pc i (cnt C 0) (cnt C 1) (cnt C 2) : ℝ) -
          79 * (Qc i (cnt C 0) (cnt C 1) (cnt C 2) : ℝ)) +
        (4 * (Qc i (cnt Xi 0) (cnt Xi 1) (cnt Xi 2) : ℝ) -
          (Pc i (cnt C 0) (cnt C 1) (cnt C 2) : ℝ) +
          5 * (Qc i (cnt C 0) (cnt C 1) (cnt C 2) : ℝ)) * Real.sqrt 79) / 4 := by
    rw [val_eq, val_eq]
    unfold tTwo
    linear_combination (-(Qc i (cnt C 0) (cnt C 1) (cnt C 2) : ℝ) / 4) * hs
  linarith

/-- The witness allocation: the bundles have `(A, B, C)`-counts
`(1,0,3), (1,0,3), (1,0,3), (2,1,2), (0,2,2), (0,2,2)`. -/
def X0 : Fin 25 → Fin 6 :=
  ![0, 1, 2, 3, 3, 3, 4, 4, 5, 5, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5]

/-- Class counts of the bundles of `X0`. -/
def tab : Fin 6 → Fin 3 → ℕ :=
  ![![1, 0, 3], ![1, 0, 3], ![1, 0, 3], ![2, 1, 2], ![0, 2, 2], ![0, 2, 2]]

theorem cnt_bundle : ∀ (i : Fin 6) (k : Fin 3), cnt (bundle X0 i) k = tab i k := by
  decide

theorem cnt_union {A B : Finset (Fin 25)} (h : Disjoint A B) (k : Fin 3) :
    cnt (A ∪ B) k = cnt A k + cnt B k := by
  unfold cnt
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem allOKc : ∀ i j : Fin 6, i ≠ j →
    ∀ c0 ∈ Finset.range (tab i 0 + tab j 0 + 1), ∀ c1 ∈ Finset.range (tab i 1 + tab j 1 + 1),
    ∀ c2 ∈ Finset.range (tab i 2 + tab j 2 + 1),
      chkc i (tab i 0) (tab i 1) (tab i 2) c0 c1 c2 ∨
      chkc i (tab i 0) (tab i 1) (tab i 2)
        (tab i 0 + tab j 0 - c0) (tab i 1 + tab j 1 - c1) (tab i 2 + tab j 2 - c2) := by
  decide +kernel

end FNAux

open FeldmanNissan2026

theorem solution : ∃ X : Fin 25 → Fin 6, IsPMMS vTwoTypes tTwo X := by
  refine ⟨FNAux.X0, ?_⟩
  intro i j hij
  have ht : 0 < tTwo := by
    unfold tTwo
    have : (5 : ℝ) < Real.sqrt 79 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have hd : Disjoint (bundle FNAux.X0 i) (bundle FNAux.X0 j) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    exact hij (hz1.symm.trans hz2)
  rw [← le_div_iff₀' ht]
  unfold mu2
  apply Finset.sup'_le
  intro C hC
  rw [le_div_iff₀' ht]
  have hCS := Finset.mem_powerset.1 hC
  -- class counts of `C` and of its complement
  have hS : ∀ k, FNAux.cnt (bundle FNAux.X0 i ∪ bundle FNAux.X0 j) k =
      FNAux.tab i k + FNAux.tab j k := by
    intro k
    rw [FNAux.cnt_union hd, FNAux.cnt_bundle, FNAux.cnt_bundle]
  have hsplit : ∀ k, FNAux.cnt C k +
      FNAux.cnt ((bundle FNAux.X0 i ∪ bundle FNAux.X0 j) \ C) k =
      FNAux.tab i k + FNAux.tab j k := by
    intro k
    rw [← FNAux.cnt_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCS, hS]
  have hD : ∀ k, FNAux.cnt ((bundle FNAux.X0 i ∪ bundle FNAux.X0 j) \ C) k =
      FNAux.tab i k + FNAux.tab j k - FNAux.cnt C k := by
    intro k
    have := hsplit k
    omega
  have hmem : ∀ k, FNAux.cnt C k ∈ Finset.range (FNAux.tab i k + FNAux.tab j k + 1) := by
    intro k
    rw [Finset.mem_range]
    have := hsplit k
    omega
  rcases FNAux.allOKc i j hij _ (hmem 0) _ (hmem 1) _ (hmem 2) with h | h
  · rw [← FNAux.cnt_bundle i 0, ← FNAux.cnt_bundle i 1, ← FNAux.cnt_bundle i 2] at h
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le) (FNAux.chkc_sound h)
  · rw [← hD 0, ← hD 1, ← hD 2,
      ← FNAux.cnt_bundle i 0, ← FNAux.cnt_bundle i 1, ← FNAux.cnt_bundle i 2] at h
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le) (FNAux.chkc_sound h)
