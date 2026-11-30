-- Prove2me | solution 1 for BourgainUnion.Euclidean.theorem_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:12:12.374557+00:00
-- url     : https://prove2.me/submissions/c72570a8-ad67-4103-8654-301d34e91a43

import Mathlib
import Definitions.hex_96.hex_f8.Def_BourgainUnion_Euclidean_VoronoiModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

namespace V26

variable {X : Type*} [MetricSpace X]

lemma terminal_lower {V : Set X} {D : ℝ} {φ : X → H2} (h : Terminal V D φ) (x y : X) :
    dist x y / D - 2 * Metric.infDist x V ≤ dist (φ x) (φ y) := by
  obtain ⟨hne, hD, hlip, hlow⟩ := h
  have hD0 : 0 < D := by linarith
  have key : (dist x y / D - dist (φ x) (φ y)) / 2 ≤ Metric.infDist x V := by
    rw [Metric.le_infDist hne]
    intro v hv
    have h1 := hlow v hv y
    have h2 := hlip x (Set.mem_univ _) v (Set.mem_univ _)
    have h3 : dist (φ v) (φ y) ≤ dist (φ v) (φ x) + dist (φ x) (φ y) := dist_triangle _ _ _
    have h4 : dist x y ≤ dist x v + dist v y := dist_triangle _ _ _
    have h5 : dist x v / D ≤ dist x v := div_le_self dist_nonneg hD
    have h6 : dist x y / D ≤ dist x v / D + dist v y / D := by
      rw [← add_div]; exact div_le_div_of_nonneg_right h4 hD0.le
    rw [dist_comm (φ v) (φ x)] at h3
    rw [one_mul] at h2
    linarith
  linarith

lemma otherRadius_le {r : ℕ} (V : Fin r → Set X) (i j : Fin r) (hj : j ≠ i) (x : X) :
    otherRadius V i x ≤ radius V j x := by
  apply csInf_le
  · exact ⟨0, by rintro q ⟨k, -, rfl⟩; exact Metric.infDist_nonneg⟩
  · exact ⟨j, hj, rfl⟩

lemma exists_ne_of_two_le {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : ∃ j : Fin r, j ≠ i := by
  by_cases h : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega⟩

lemma otherRadius_mem {r : ℕ} (V : Fin r → Set X) (i : Fin r) (hr : 2 ≤ r) (x : X) :
    ∃ j, j ≠ i ∧ otherRadius V i x = radius V j x := by
  have hne : {q | ∃ j : Fin r, j ≠ i ∧ q = radius V j x}.Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne_of_two_le hr i
    exact ⟨_, j, hj, rfl⟩
  have hfin : {q | ∃ j : Fin r, j ≠ i ∧ q = radius V j x}.Finite := by
    apply (Set.finite_range (fun j : Fin r => radius V j x)).subset
    rintro q ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
  obtain ⟨j, hj, h⟩ := hne.csInf_mem hfin
  exact ⟨j, hj, h⟩

lemma radius_lip {r : ℕ} (V : Fin r → Set X) (j : Fin r) (x y : X) :
    radius V j x ≤ radius V j y + dist x y := Metric.infDist_le_infDist_add_dist

lemma otherRadius_lip {r : ℕ} (V : Fin r → Set X) (i : Fin r) (hr : 2 ≤ r) (x y : X) :
    otherRadius V i x ≤ otherRadius V i y + dist x y := by
  obtain ⟨j, hj, h⟩ := otherRadius_mem V i hr y
  rw [h]
  exact (otherRadius_le V i j hj x).trans (radius_lip V j x y)

lemma height_nonneg {r : ℕ} (V : Fin r → Set X) (i : Fin r) (x : X) : 0 ≤ height V i x :=
  le_max_right _ _

lemma height_lip {r : ℕ} (V : Fin r → Set X) (i : Fin r) (hr : 2 ≤ r) (x y : X) :
    height V i x ≤ height V i y + dist x y := by
  unfold height
  apply max_le
  · have h1 := otherRadius_lip V i hr x y
    have h2 := radius_lip V i y x
    rw [dist_comm] at h2
    have h3 : (otherRadius V i y - radius V i y) / 2 ≤
        max ((otherRadius V i y - radius V i y) / 2) 0 := le_max_left _ _
    linarith
  · have := height_nonneg V i y
    unfold height at this
    linarith [dist_nonneg (x := x) (y := y)]

lemma height_abs {r : ℕ} (V : Fin r → Set X) (i : Fin r) (hr : 2 ≤ r) (x y : X) :
    |height V i x - height V i y| ≤ dist x y := by
  rw [abs_le]
  have h1 := height_lip V i hr x y
  have h2 := height_lip V i hr y x
  rw [dist_comm] at h2
  constructor <;> linarith

lemma cell_of_height_pos {r : ℕ} (V : Fin r → Set X) (i : Fin r) (x : X)
    (h : 0 < height V i x) : x ∈ cell V i := by
  intro j hj
  have hlt : radius V i x < otherRadius V i x := by
    unfold height at h
    by_contra hc
    push Not at hc
    have : (otherRadius V i x - radius V i x) / 2 ≤ 0 := by linarith
    have := max_eq_right this
    linarith
  exact hlt.trans_le (otherRadius_le V i j hj x)

lemma height_unique {r : ℕ} (V : Fin r → Set X) (i j : Fin r) (x : X)
    (hi : height V i x ≠ 0) (hj : height V j x ≠ 0) : i = j := by
  by_contra hij
  have hi' := cell_of_height_pos V i x (lt_of_le_of_ne (height_nonneg V i x) (Ne.symm hi))
  have hj' := cell_of_height_pos V j x (lt_of_le_of_ne (height_nonneg V j x) (Ne.symm hj))
  have a1 := hi' j (Ne.symm hij)
  have a2 := hj' i hij
  linarith

lemma card_le_one_height {r : ℕ} (V : Fin r → Set X) (x : X) :
    (Finset.univ.filter (fun i => height V i x ≠ 0)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter] at hi hj
  exact height_unique V i j x hi.2 hj.2

end V26

open V26 in
theorem solution (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ψ : H2 → ℝ → H2) (hψ : HyperplaneCollapse a b ψ)
    (X : Type*) [MetricSpace X] (r : ℕ) (hr : 1 ≤ r) (D : ℝ) (hD : 1 ≤ D)
    (V : Fin r → Set X) (φ : Fin r → X → H2)
    (hφ : ∀ i, Terminal (V i) D (φ i)) :
    LipOn (max 1 (2*Real.sqrt 2*b)) (voronoiMap V φ ψ) Set.univ ∧
    ∀ i x, x ∈ cell V i → ∀ y,
      min 1 (a/2) * gap V D i x y ≤
        dist (voronoiMap V φ ψ x) (voronoiMap V φ ψ y) := by
  obtain ⟨hψ0, hψd⟩ := hψ
  have hcoord : ∀ x i, (voronoiMap V φ ψ x) i =
      (if r = 1 then φ i x else ψ (φ i x) (height V i x)) := by
    intro x i; rfl
  have hD0 : 0 < D := by linarith
  refine ⟨?_, ?_⟩
  · intro x _ y _
    set d := dist x y with hd
    have hd0 : 0 ≤ d := dist_nonneg
    have hM : 0 ≤ max 1 (2 * Real.sqrt 2 * b) * d :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hd0
    have hsq : dist (voronoiMap V φ ψ x) (voronoiMap V φ ψ y) ^ 2 ≤
        (max 1 (2 * Real.sqrt 2 * b) * d) ^ 2 := by
      rw [PiLp.dist_sq_eq_of_L2]
      simp only [hcoord]
      rcases Nat.lt_or_ge r 2 with hr1 | hr2
      · have hr1' : r = 1 := by omega
        subst hr1'
        simp only [↓reduceIte, Fin.sum_univ_one]
        have h1 : dist (φ 0 x) (φ 0 y) ≤ d := by
          have := (hφ 0).2.2.1 x (Set.mem_univ _) y (Set.mem_univ _)
          linarith
        have h2 : d ≤ max 1 (2 * Real.sqrt 2 * b) * d :=
          le_mul_of_one_le_left hd0 (le_max_left _ _)
        have h3 := dist_nonneg (x := φ 0 x) (y := φ 0 y)
        nlinarith
      · have hr1 : r ≠ 1 := by omega
        simp only [hr1, if_false]
        have hterm : ∀ i, dist (ψ (φ i x) (height V i x)) (ψ (φ i y) (height V i y)) ^ 2 ≤
            (2 * b * d) ^ 2 * ((if height V i x ≠ 0 then (1:ℝ) else 0) +
              (if height V i y ≠ 0 then (1:ℝ) else 0)) := by
          intro i
          by_cases hx : height V i x ≠ 0
          · have hup := (hψd (φ i x) (φ i y) (height V i x) (height V i y)
              (height_nonneg V i x) (height_nonneg V i y)).2
            have hmin := min_le_left (dist (φ i x) (φ i y) + |height V i x - height V i y|)
              (height V i x + height V i y)
            have hφl : dist (φ i x) (φ i y) ≤ d := by
              have := (hφ i).2.2.1 x (Set.mem_univ _) y (Set.mem_univ _); linarith
            have hhl := height_abs V i hr2 x y
            have hle : dist (ψ (φ i x) (height V i x)) (ψ (φ i y) (height V i y)) ≤ 2 * b * d := by
              calc _ ≤ b * min (dist (φ i x) (φ i y) + |height V i x - height V i y|)
                    (height V i x + height V i y) := hup
                _ ≤ b * (d + d) := by
                    apply mul_le_mul_of_nonneg_left _ hb.le; linarith
                _ = 2 * b * d := by ring
            have hnn := dist_nonneg (x := ψ (φ i x) (height V i x)) (y := ψ (φ i y) (height V i y))
            have : (if height V i y ≠ 0 then (1:ℝ) else 0) ≥ 0 := by split_ifs <;> norm_num
            rw [if_pos hx]
            have h2 : dist (ψ (φ i x) (height V i x)) (ψ (φ i y) (height V i y)) ^ 2 ≤
                (2 * b * d) ^ 2 := pow_le_pow_left₀ hnn hle 2
            nlinarith [sq_nonneg (2 * b * d)]
          · by_cases hy : height V i y ≠ 0
            · have hup := (hψd (φ i x) (φ i y) (height V i x) (height V i y)
                (height_nonneg V i x) (height_nonneg V i y)).2
              have hmin := min_le_left (dist (φ i x) (φ i y) + |height V i x - height V i y|)
                (height V i x + height V i y)
              have hφl : dist (φ i x) (φ i y) ≤ d := by
                have := (hφ i).2.2.1 x (Set.mem_univ _) y (Set.mem_univ _); linarith
              have hhl := height_abs V i hr2 x y
              have hle : dist (ψ (φ i x) (height V i x)) (ψ (φ i y) (height V i y)) ≤
                  2 * b * d := by
                calc _ ≤ b * min (dist (φ i x) (φ i y) + |height V i x - height V i y|)
                      (height V i x + height V i y) := hup
                  _ ≤ b * (d + d) := by
                      apply mul_le_mul_of_nonneg_left _ hb.le; linarith
                  _ = 2 * b * d := by ring
              have hnn := dist_nonneg (x := ψ (φ i x) (height V i x))
                (y := ψ (φ i y) (height V i y))
              rw [if_neg hx, if_pos hy]
              have h2 : dist (ψ (φ i x) (height V i x)) (ψ (φ i y) (height V i y)) ^ 2 ≤
                  (2 * b * d) ^ 2 := pow_le_pow_left₀ hnn hle 2
              linarith
            · push Not at hx hy
              rw [hx, hy, hψ0, hψ0]
              simp
        calc ∑ i, dist (ψ (φ i x) (height V i x)) (ψ (φ i y) (height V i y)) ^ 2
            ≤ ∑ i, (2 * b * d) ^ 2 * ((if height V i x ≠ 0 then (1:ℝ) else 0) +
              (if height V i y ≠ 0 then (1:ℝ) else 0)) := Finset.sum_le_sum (fun i _ => hterm i)
          _ = (2 * b * d) ^ 2 *
              (((Finset.univ.filter (fun i => height V i x ≠ 0)).card : ℝ) +
               ((Finset.univ.filter (fun i => height V i y ≠ 0)).card : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
          _ ≤ (2 * b * d) ^ 2 * (1 + 1) := by
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              have h1 : ((Finset.univ.filter (fun i => height V i x ≠ 0)).card : ℝ) ≤ 1 := by
                exact_mod_cast card_le_one_height V x
              have h2 : ((Finset.univ.filter (fun i => height V i y ≠ 0)).card : ℝ) ≤ 1 := by
                exact_mod_cast card_le_one_height V y
              linarith
          _ = (2 * Real.sqrt 2 * b * d) ^ 2 := by
              rw [show (2 * Real.sqrt 2 * b * d) ^ 2 = 4 * (Real.sqrt 2) ^ 2 * b ^ 2 * d ^ 2 by ring,
                Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
              ring
          _ ≤ (max 1 (2 * Real.sqrt 2 * b) * d) ^ 2 := by
              have hpos : 0 ≤ 2 * Real.sqrt 2 * b * d := by positivity
              apply pow_le_pow_left₀ hpos
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd0
    exact (pow_le_pow_iff_left₀ dist_nonneg hM (by norm_num)).mp hsq
  · intro i x _ y
    have hcoordle := PiLp.dist_apply_le (voronoiMap V φ ψ x) (voronoiMap V φ ψ y) i
    rw [hcoord, hcoord] at hcoordle
    have hTl := terminal_lower (hφ i) x y
    rw [show Metric.infDist x (V i) = radius V i x from rfl] at hTl
    have hmpos : 0 < min 1 (a / 2) := lt_min one_pos (by linarith)
    have hmle1 : min 1 (a / 2) ≤ 1 := min_le_left _ _
    have hmle2 : min 1 (a / 2) ≤ a / 2 := min_le_right _ _
    have hdist0 := dist_nonneg (x := voronoiMap V φ ψ x) (y := voronoiMap V φ ψ y)
    rcases Nat.lt_or_ge r 2 with hr1 | hr2
    · have hr1' : r = 1 := by omega
      simp only [hr1', if_true] at hcoordle
      unfold gap
      simp only [hr1', if_true]
      set G := dist x y / (2 * D) - radius V i x
      have hG : 2 * G ≤ dist (φ i x) (φ i y) := by
        have : dist x y / D = 2 * (dist x y / (2 * D)) := by field_simp
        simp only [G]
        linarith
      by_cases hGs : G ≤ 0
      · nlinarith
      · push Not at hGs
        nlinarith
    · have hr1 : r ≠ 1 := by omega
      simp only [hr1, if_false] at hcoordle
      unfold gap
      simp only [hr1, if_false]
      set m := min (dist x y / (2 * D)) (otherRadius V i x)
      set G := m - radius V i x
      by_cases hGs : G ≤ 0
      · nlinarith
      · push Not at hGs
        have hm1 : m ≤ dist x y / (2 * D) := min_le_left _ _
        have hm2 : m ≤ otherRadius V i x := min_le_right _ _
        have hdD : dist x y / D = 2 * (dist x y / (2 * D)) := by field_simp
        have hA : G / 2 ≤ dist (φ i x) (φ i y) + |height V i x - height V i y| := by
          have := abs_nonneg (height V i x - height V i y)
          simp only [G] at *
          linarith
        have hB : G / 2 ≤ height V i x + height V i y := by
          have h1 : (otherRadius V i x - radius V i x) / 2 ≤ height V i x := le_max_left _ _
          have := height_nonneg V i y
          simp only [G] at *
          linarith
        have hlow := (hψd (φ i x) (φ i y) (height V i x) (height V i y)
          (height_nonneg V i x) (height_nonneg V i y)).1
        have hmin : G / 2 ≤ min (dist (φ i x) (φ i y) + |height V i x - height V i y|)
            (height V i x + height V i y) := le_min hA hB
        have : a * (G / 2) ≤ dist (ψ (φ i x) (height V i x)) (ψ (φ i y) (height V i y)) :=
          le_trans (mul_le_mul_of_nonneg_left hmin ha.le) hlow
        nlinarith
