-- Prove2me | solution 1 for LefebvreVariations.square_peg_triangle
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:33:38.541343+00:00
-- url     : https://prove2.me/submissions/3962aaeb-19e3-46d4-8a1a-57efa2a3b63b

import Mathlib
import Definitions.hex_0e.hex_19.Def_SchoenfliesCurveCore
import Definitions.hex_c2.hex_ba.Def_SquarePeg_shapes


open Schoenflies

open RealInnerProductSpace in
theorem tri_edge_frontier (x y z p : Plane) (h : ¬ Collinear ℝ ({x, y, z} : Set Plane))
    (hp : p ∈ segment ℝ y z) : p ∈ frontier (convexHull ℝ ({x, y, z} : Set Plane)) := by
  set u : Plane := z - y with hu_def
  set t : ℝ := ⟪x - y, u⟫ / ‖u‖ ^ 2 with ht
  set w : Plane := (x - y) - t • u with hw
  have hu : u ≠ 0 := by
    intro h0
    apply h
    have hz : z = y := by rw [← sub_eq_zero]; exact h0
    rw [collinear_iff_of_mem (p₀ := y) (by simp)]
    refine ⟨x - y, ?_⟩
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hz]⟩
  have hw0 : w ≠ 0 := by
    intro h0
    apply h
    rw [collinear_iff_of_mem (p₀ := y) (by simp)]
    refine ⟨u, ?_⟩
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨t, ?_⟩
      have : q - y = t • u := by rw [← sub_eq_zero]; rw [hw] at h0; rw [← h0]
      rw [vadd_eq_add, ← this]; abel
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [hu_def]⟩
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have huw : ⟪u, w⟫ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ht,
      real_inner_comm]
    field_simp
    ring
  have hxw : ⟪x - y, w⟫ = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have : x - y = w + t • u := by rw [hw]; abel
    rw [this, inner_add_left, inner_smul_left, huw]
    simp
  rw [segment_eq_image'] at hp
  obtain ⟨α, hα, rfl⟩ := hp
  have hpmem : y + α • (z - y) ∈ segment ℝ y z := by rw [segment_eq_image']; exact ⟨α, hα, rfl⟩
  have hsub : convexHull ℝ ({x, y, z} : Set Plane) ⊆
      {q : Plane | 0 ≤ ⟪q - (y + α • (z - y)), w⟫} := by
    apply convexHull_min
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      simp only [Set.mem_ofPred_eq]
      rcases hq with rfl | rfl | rfl
      · have : q - (y + α • (z - y)) = (q - y) - α • u := by rw [hu_def]; abel
        rw [this, inner_sub_left, inner_smul_left, huw, hxw]; simp
      · have : q - (q + α • (z - q)) = -(α • u) := by rw [hu_def]; abel
        rw [this, inner_neg_left, inner_smul_left, huw]; simp
      · have : q - (y + α • (q - y)) = (1 - α) • u := by simp only [hu_def, sub_smul, one_smul]; abel
        rw [this, inner_smul_left, huw]; simp
    · have : {q : Plane | 0 ≤ ⟪q - (y + α • (z - y)), w⟫} =
          {q : Plane | ⟪(y + α • (z - y)), w⟫ ≤ ⟪w, q⟫} := by
        ext q; simp [inner_sub_left, real_inner_comm w q]
      rw [this]
      exact convex_halfSpace_ge (innerₗ Plane w).isLinear _
  refine ⟨subset_closure (segment_subset_convexHull (by simp) (by simp) hpmem), ?_⟩
  · intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball⟩ := hint
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set q : Plane := (y + α • (z - y)) - (ε / (2 * ‖w‖)) • w
    have hq : q ∈ Metric.ball (y + α • (z - y)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : q - (y + α • (z - y)) = -((ε / (2 * ‖w‖)) • w) := by simp [q]
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
      linarith
    have := hsub (hball hq)
    simp only [Set.mem_ofPred_eq, q, sub_sub_cancel_left, inner_neg_left, inner_smul_left,
      real_inner_self_eq_norm_sq] at this
    simp at this
    have : 0 < ε / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
    linarith

open RealInnerProductSpace in
theorem tri_sq_aux (a b c u v : Plane) (t : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (huv : ⟪u, v⟫ = 0)
    (ha : a = b + v + t • u) (hc : c = b + u) :
    SquarePeg.IsSquare (b + (‖u‖ / (‖u‖ + ‖v‖) * t) • (c - b))
      (b + (1 + ‖u‖ / (‖u‖ + ‖v‖) * (t - 1)) • (c - b))
      (c + (‖u‖ / (‖u‖ + ‖v‖)) • (a - c)) (b + (‖u‖ / (‖u‖ + ‖v‖)) • (a - b)) := by
  subst ha hc
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set l : ℝ := ‖u‖ / (‖u‖ + ‖v‖) with hl
  have hl1 : 1 - l = ‖v‖ / (‖u‖ + ‖v‖) := by rw [hl]; field_simp; ring
  have hlpos : 0 < l := by positivity
  have hl1pos : 0 < 1 - l := by rw [hl1]; positivity
  have horth : ⟪(1 - l) • u, l • v⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, huv]; simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · module
  · rw [dist_eq_norm, dist_eq_norm]
    have e1 : b + (l * t) • (b + u - b) - (b + u + l • (b + v + t • u - (b + u))) =
        -((1 - l) • u + l • v) := by module
    have e2 : b + (1 + l * (t - 1)) • (b + u - b) - (b + l • (b + v + t • u - b)) =
        (1 - l) • u - l • v := by module
    rw [e1, e2, norm_neg]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, norm_sub_sq_real, horth]; ring
  · intro he
    have : b + (1 + l * (t - 1)) • (b + u - b) - (b + (l * t) • (b + u - b)) = (1 - l) • u := by
      module
    rw [← he, sub_self] at this
    exact hu ((smul_eq_zero.mp this.symm).resolve_left hl1pos.ne')
  · intro he
    have : b + u + l • (b + v + t • u - (b + u)) - (b + (1 + l * (t - 1)) • (b + u - b)) =
        l • v := by module
    rw [← he, sub_self] at this
    exact hv ((smul_eq_zero.mp this.symm).resolve_left hlpos.ne')
  · rw [dist_eq_norm, dist_eq_norm]
    have e1 : b + (l * t) • (b + u - b) - (b + (1 + l * (t - 1)) • (b + u - b)) =
        -((1 - l) • u) := by module
    have e2 : b + (1 + l * (t - 1)) • (b + u - b) - (b + u + l • (b + v + t • u - (b + u))) =
        -(l • v) := by module
    rw [e1, e2, norm_neg, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hl1pos, abs_of_pos hlpos, hl1, hl]
    field_simp

open RealInnerProductSpace in
theorem tri_square_base (a b c : Plane) (h : ¬ Collinear ℝ ({a, b, c} : Set Plane))
    (hb : ‖a - c‖ ≤ ‖c - b‖) (hc : ‖a - b‖ ≤ ‖b - c‖) :
    ∃ p1 p2 p3 p4 : Plane,
      p1 ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) ∧
      p2 ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) ∧
      p3 ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) ∧
      p4 ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) ∧
      SquarePeg.IsSquare p1 p2 p3 p4 := by
  set u : Plane := c - b with hu_def
  set t : ℝ := ⟪a - b, u⟫ / ‖u‖ ^ 2 with ht
  set v : Plane := (a - b) - t • u with hv
  have hu : u ≠ 0 := by
    intro h0
    apply h
    have hz : c = b := by rw [← sub_eq_zero]; exact h0
    rw [collinear_iff_of_mem (p₀ := b) (by simp)]
    refine ⟨a - b, ?_⟩
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hz]⟩
  have hv0 : v ≠ 0 := by
    intro h0
    apply h
    rw [collinear_iff_of_mem (p₀ := b) (by simp)]
    refine ⟨u, ?_⟩
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨t, ?_⟩
      have : q - b = t • u := by rw [← sub_eq_zero]; rw [hv] at h0; rw [← h0]
      rw [vadd_eq_add, ← this]; abel
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [hu_def]⟩
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have huv : ⟪u, v⟫ = 0 := by
    rw [hv, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ht,
      real_inner_comm]
    field_simp
    ring
  -- law of cosines gives both base angles non-obtuse, so t ∈ [0, 1]
  have hcos1 : ‖a - c‖ ^ 2 = ‖a - b‖ ^ 2 - 2 * ⟪a - b, u⟫ + ‖u‖ ^ 2 := by
    rw [← norm_sub_sq_real]; congr 2; rw [hu_def]; abel
  have hcos2 : ‖a - b‖ ^ 2 = ‖a - c‖ ^ 2 + 2 * ⟪a - b, u⟫ - ‖u‖ ^ 2 := by linarith
  have hbc : ‖b - c‖ = ‖u‖ := by rw [hu_def, norm_sub_rev]
  have hi0 : 0 ≤ ⟪a - b, u⟫ := by
    have : ‖a - c‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith [sq_nonneg ‖a - b‖]
  have hi1 : ⟪a - b, u⟫ ≤ ‖u‖ ^ 2 := by
    have : ‖a - b‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbc ▸ hc) 2
    nlinarith [sq_nonneg ‖a - c‖]
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; exact hi1
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set l : ℝ := ‖u‖ / (‖u‖ + ‖v‖) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one (by positivity)]; linarith
  have hS1 : ({b, c, a} : Set Plane) = {a, b, c} := by ext; simp; tauto
  have hS2 : ({c, b, a} : Set Plane) = {a, b, c} := by ext; simp; tauto
  have e1 : ∀ p ∈ segment ℝ b c, p ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) :=
    fun p hp => tri_edge_frontier a b c p h hp
  have e2 : ∀ p ∈ segment ℝ c a, p ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) :=
    fun p hp => hS1 ▸ tri_edge_frontier b c a p (hS1 ▸ h) hp
  have e3 : ∀ p ∈ segment ℝ b a, p ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) :=
    fun p hp => hS2 ▸ tri_edge_frontier c b a p (hS2 ▸ h) hp
  refine ⟨b + (l * t) • (c - b), b + (1 + l * (t - 1)) • (c - b), c + l • (a - c),
    b + l • (a - b), e1 _ ?_, e1 _ ?_, e2 _ ?_, e3 _ ?_,
    tri_sq_aux a b c u v t hu hv0 huv (by rw [hv]; abel) (by rw [hu_def]; abel)⟩
  · rw [segment_eq_image']
    exact ⟨l * t, ⟨by positivity, by nlinarith⟩, rfl⟩
  · rw [segment_eq_image']
    exact ⟨1 + l * (t - 1), ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rw [segment_eq_image']
    exact ⟨l, ⟨hl0, hl1⟩, rfl⟩
  · rw [segment_eq_image']
    exact ⟨l, ⟨hl0, hl1⟩, rfl⟩

theorem solution (a b c : Plane) (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    ∃ p1 p2 p3 p4 : Plane,
      p1 ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) ∧
      p2 ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) ∧
      p3 ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) ∧
      p4 ∈ frontier (convexHull ℝ ({a, b, c} : Set Plane)) ∧
      SquarePeg.IsSquare p1 p2 p3 p4 := by
  have hab : ‖a - b‖ = ‖b - a‖ := norm_sub_rev _ _
  have hac : ‖a - c‖ = ‖c - a‖ := norm_sub_rev _ _
  have hbc : ‖b - c‖ = ‖c - b‖ := norm_sub_rev _ _
  rcases le_total ‖a - c‖ ‖b - c‖ with h1 | h1 <;>
  rcases le_total ‖a - b‖ ‖b - c‖ with h2 | h2 <;>
  rcases le_total ‖a - b‖ ‖a - c‖ with h3 | h3
  all_goals first
    | exact tri_square_base a b c h (by linarith) (by linarith)
    | (have hS : ({b, a, c} : Set Plane) = {a, b, c} := by ext; simp; tauto
       rw [← hS] at h ⊢
       exact tri_square_base b a c h (by linarith) (by linarith))
    | (have hS : ({c, a, b} : Set Plane) = {a, b, c} := by ext; simp; tauto
       rw [← hS] at h ⊢
       exact tri_square_base c a b h (by linarith) (by linarith))
