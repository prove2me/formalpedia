-- Prove2me | solution 1 for LefebvreVariations.es_convex_quadrilateral_five
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:07:34.48841+00:00
-- url     : https://prove2.me/submissions/ddd80fb5-caea-4094-8575-3482877730f5

import Mathlib

set_option linter.unusedSimpArgs false

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def kD (p q r : E2) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

lemma kD_ne {p q r : E2} (h : ¬ Collinear ℝ ({p, q, r} : Set E2)) : kD p q r ≠ 0 := by
  intro hD
  apply h
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  unfold kD at hD
  by_cases h0 : q 0 - p 0 = 0
  · by_cases h1 : q 1 - p 1 = 0
    · refine ⟨r - p, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨0, ?_⟩
        ext i; fin_cases i <;> simp <;> linarith
      · exact ⟨1, by simp⟩
    · refine ⟨q - p, ?_⟩
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨(z 1 - p 1) / (q 1 - p 1), ?_⟩
        ext i; fin_cases i <;> simp <;> field_simp <;> nlinarith
  · refine ⟨q - p, ?_⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨(z 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp <;> nlinarith

lemma kD_half_convex (k : ℝ) (u v : E2) : Convex ℝ {z : E2 | 0 ≤ k * kD u v z} := by
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have : k * kD u v (a • x + (1 - a) • y) = a * (k * kD u v x) + (1 - a) * (k * kD u v y) := by
    simp [kD]; ring
  rw [this]; positivity

lemma kD_hull {p q r x : E2} (hx : x ∈ convexHull ℝ ({p, q, r} : Set E2)) :
    0 ≤ kD p q r * kD p q x ∧ 0 ≤ kD p q r * kD q r x ∧ 0 ≤ kD p q r * kD r p x := by
  have key : ∀ u v : E2, ({p, q, r} : Set E2) ⊆ {z | 0 ≤ kD p q r * kD u v z} →
      0 ≤ kD p q r * kD u v x := fun u v hs => convexHull_min hs (kD_half_convex _ u v) hx
  refine ⟨key p q ?_, key q r ?_, key r p ?_⟩ <;>
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h <;> rw [h] <;> simp only [Set.mem_ofPred_eq] <;>
      (unfold kD; nlinarith [mul_self_nonneg ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0))])

lemma sg_eq {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (h : 0 ≤ u * v) :
    decide (0 < u) = decide (0 < v) := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv <;>
    simp [hu, hv, hu.le, hv.le, not_lt.mpr] <;> nlinarith

lemma sg_ne {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (h : 0 ≤ u * -v) :
    decide (0 < u) = !decide (0 < v) := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv <;>
    simp [hu, hv, hu.le, hv.le, not_lt.mpr] <;> nlinarith

lemma sg_four {w x y z : ℝ} (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : w - x + y - z = 0) :
    ¬ (decide (0 < w) = !decide (0 < x) ∧ (!decide (0 < x)) = decide (0 < y) ∧
      decide (0 < y) = !decide (0 < z)) := by
  rcases lt_or_gt_of_ne hw with hw | hw <;> rcases lt_or_gt_of_ne hx with hx | hx <;>
    rcases lt_or_gt_of_ne hy with hy | hy <;> rcases lt_or_gt_of_ne hz with hz | hz <;>
    simp [hw, hx, hy, hz, hw.le, hx.le, hy.le, hz.le, not_lt.mpr] <;> linarith

lemma conv4 {p q r s : E2}
    (h1 : p ∉ convexHull ℝ ({q, r, s} : Set E2)) (h2 : q ∉ convexHull ℝ ({p, r, s} : Set E2))
    (h3 : r ∉ convexHull ℝ ({p, q, s} : Set E2)) (h4 : s ∉ convexHull ℝ ({p, q, r} : Set E2)) :
    ConvexIndependent ℝ ((↑) : (↑({p, q, r, s} : Finset E2) : Set E2) → E2) := by
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  intro x hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact fun hm => h1 (convexHull_mono (by intro y hy; simp at hy ⊢; tauto) hm)
  · exact fun hm => h2 (convexHull_mono (by intro y hy; simp at hy ⊢; tauto) hm)
  · exact fun hm => h3 (convexHull_mono (by intro y hy; simp at hy ⊢; tauto) hm)
  · exact fun hm => h4 (convexHull_mono (by intro y hy; simp at hy ⊢; tauto) hm)


def kH (w x y z : Bool) : Bool := !(w == !x && (!x) == y && y == !z)

def kN (t u v w : Bool) : Bool := !(t == u && t == v && t == w)

lemma kN_iff (t u v w : Bool) : kN t u v w = true ↔ ¬ (t = u ∧ t = v ∧ t = w) := by
  cases t <;> cases u <;> cases v <;> cases w <;> decide

lemma kH_of {w x y z : ℝ} (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : w - x + y - z = 0) :
    kH (decide (0 < w)) (decide (0 < x)) (decide (0 < y)) (decide (0 < z)) = true := by
  have := sg_four hw hx hy hz h
  revert this
  cases decide (0 < w) <;> cases decide (0 < x) <;> cases decide (0 < y) <;>
    cases decide (0 < z) <;> decide







theorem klein_core : ∀ x012 x013 x014 x023 x024 x034 x123 x124 x134 x234 : Bool,
    kH (x123) (x023) (x013) (x012) = true →
    kH (x124) (x024) (x014) (x012) = true →
    kH (x134) (x034) (x014) (x013) = true →
    kH (x234) (x034) (x024) (x023) = true →
    kH (x234) (x134) (x124) (x123) = true →
    ((kN (x123) (x012) (x023) (!x013) && kN (x023) (!x012) (x123) (x013) && kN (x013) (x012) (!x123) (x023) && kN (x012) (x013) (x123) (!x023)) ||
    (kN (x124) (x012) (x024) (!x014) && kN (x024) (!x012) (x124) (x014) && kN (x014) (x012) (!x124) (x024) && kN (x012) (x014) (x124) (!x024)) ||
    (kN (x134) (x013) (x034) (!x014) && kN (x034) (!x013) (x134) (x014) && kN (x014) (x013) (!x134) (x034) && kN (x013) (x014) (x134) (!x034)) ||
    (kN (x234) (x023) (x034) (!x024) && kN (x034) (!x023) (x234) (x024) && kN (x024) (x023) (!x234) (x034) && kN (x023) (x024) (x234) (!x034)) ||
    (kN (x234) (x123) (x134) (!x124) && kN (x134) (!x123) (x234) (x124) && kN (x124) (x123) (!x234) (x134) && kN (x123) (x124) (x234) (!x134))) = true := by
  intro x012 x013 x014 x023 x024 x034 x123 x124 x134 x234
  cases x012 <;> cases x013 <;> cases x014 <;> cases x023 <;> cases x024 <;> cases x034 <;> cases x123 <;> cases x124 <;> cases x134 <;> cases x234 <;> decide

theorem solution (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : S.card = 5)
    (hgen : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ T ⊆ S, T.card = 4 ∧
      ConvexIndependent ℝ ((↑) : (↑T : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨a, S1, ha, rfl, h1⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨b, S2, hb, rfl, h2⟩ := Finset.card_eq_succ.mp h1
  obtain ⟨c, d, e, hcd, hce, hde, rfl⟩ := Finset.card_eq_three.mp h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  obtain ⟨hab, hac, had, hae⟩ := ha
  obtain ⟨hbc, hbd, hbe⟩ := hb
  have n012 : kD a b c ≠ 0 := kD_ne (hgen a (by simp) b (by simp) c (by simp) hab hbc hac)
  have n013 : kD a b d ≠ 0 := kD_ne (hgen a (by simp) b (by simp) d (by simp) hab hbd had)
  have n014 : kD a b e ≠ 0 := kD_ne (hgen a (by simp) b (by simp) e (by simp) hab hbe hae)
  have n023 : kD a c d ≠ 0 := kD_ne (hgen a (by simp) c (by simp) d (by simp) hac hcd had)
  have n024 : kD a c e ≠ 0 := kD_ne (hgen a (by simp) c (by simp) e (by simp) hac hce hae)
  have n034 : kD a d e ≠ 0 := kD_ne (hgen a (by simp) d (by simp) e (by simp) had hde hae)
  have n123 : kD b c d ≠ 0 := kD_ne (hgen b (by simp) c (by simp) d (by simp) hbc hcd hbd)
  have n124 : kD b c e ≠ 0 := kD_ne (hgen b (by simp) c (by simp) e (by simp) hbc hce hbe)
  have n134 : kD b d e ≠ 0 := kD_ne (hgen b (by simp) d (by simp) e (by simp) hbd hde hbe)
  have n234 : kD c d e ≠ 0 := kD_ne (hgen c (by simp) d (by simp) e (by simp) hcd hde hce)
  have core := klein_core (decide (0 < kD a b c)) (decide (0 < kD a b d)) (decide (0 < kD a b e)) (decide (0 < kD a c d)) (decide (0 < kD a c e)) (decide (0 < kD a d e)) (decide (0 < kD b c d)) (decide (0 < kD b c e)) (decide (0 < kD b d e)) (decide (0 < kD c d e))
    (kH_of n123 n023 n013 n012 (by unfold kD; ring))
    (kH_of n124 n024 n014 n012 (by unfold kD; ring))
    (kH_of n134 n034 n014 n013 (by unfold kD; ring))
    (kH_of n234 n034 n024 n023 (by unfold kD; ring))
    (kH_of n234 n134 n124 n123 (by unfold kD; ring))
  simp only [Bool.or_eq_true, Bool.and_eq_true, kN_iff] at core
  rcases core with ((((C | C) | C) | C) | C)
  · refine ⟨{a, b, c, d}, by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with h | h | h | h <;> simp [h], by simp [Finset.card_insert_of_notMem, hab, Ne.symm hab, hac, Ne.symm hac, had, Ne.symm had, hae, Ne.symm hae, hbc, Ne.symm hbc, hbd, Ne.symm hbd, hbe, Ne.symm hbe, hcd, Ne.symm hcd, hce, Ne.symm hce, hde, Ne.symm hde], conv4 ?_ ?_ ?_ ?_⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.1 ⟨sg_eq n123 n012 (by linarith [show kD b c d * kD b c a = kD b c d * (kD a b c) by unfold kD; ring]),
        sg_eq n123 n023 (by linarith [show kD b c d * kD c d a = kD b c d * (kD a c d) by unfold kD; ring]),
        sg_ne n123 n013 (by linarith [show kD b c d * kD d b a = kD b c d * (-kD a b d) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.2 ⟨sg_ne n023 n012 (by linarith [show kD a c d * kD a c b = kD a c d * (-kD a b c) by unfold kD; ring]),
        sg_eq n023 n123 (by linarith [show kD a c d * kD c d b = kD a c d * (kD b c d) by unfold kD; ring]),
        sg_eq n023 n013 (by linarith [show kD a c d * kD d a b = kD a c d * (kD a b d) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.2 ⟨sg_eq n013 n012 (by linarith [show kD a b d * kD a b c = kD a b d * (kD a b c) by unfold kD; ring]),
        sg_ne n013 n123 (by linarith [show kD a b d * kD b d c = kD a b d * (-kD b c d) by unfold kD; ring]),
        sg_eq n013 n023 (by linarith [show kD a b d * kD d a c = kD a b d * (kD a c d) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.2 ⟨sg_eq n012 n013 (by linarith [show kD a b c * kD a b d = kD a b c * (kD a b d) by unfold kD; ring]),
        sg_eq n012 n123 (by linarith [show kD a b c * kD b c d = kD a b c * (kD b c d) by unfold kD; ring]),
        sg_ne n012 n023 (by linarith [show kD a b c * kD c a d = kD a b c * (-kD a c d) by unfold kD; ring])⟩
  · refine ⟨{a, b, c, e}, by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with h | h | h | h <;> simp [h], by simp [Finset.card_insert_of_notMem, hab, Ne.symm hab, hac, Ne.symm hac, had, Ne.symm had, hae, Ne.symm hae, hbc, Ne.symm hbc, hbd, Ne.symm hbd, hbe, Ne.symm hbe, hcd, Ne.symm hcd, hce, Ne.symm hce, hde, Ne.symm hde], conv4 ?_ ?_ ?_ ?_⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.1 ⟨sg_eq n124 n012 (by linarith [show kD b c e * kD b c a = kD b c e * (kD a b c) by unfold kD; ring]),
        sg_eq n124 n024 (by linarith [show kD b c e * kD c e a = kD b c e * (kD a c e) by unfold kD; ring]),
        sg_ne n124 n014 (by linarith [show kD b c e * kD e b a = kD b c e * (-kD a b e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.2 ⟨sg_ne n024 n012 (by linarith [show kD a c e * kD a c b = kD a c e * (-kD a b c) by unfold kD; ring]),
        sg_eq n024 n124 (by linarith [show kD a c e * kD c e b = kD a c e * (kD b c e) by unfold kD; ring]),
        sg_eq n024 n014 (by linarith [show kD a c e * kD e a b = kD a c e * (kD a b e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.2 ⟨sg_eq n014 n012 (by linarith [show kD a b e * kD a b c = kD a b e * (kD a b c) by unfold kD; ring]),
        sg_ne n014 n124 (by linarith [show kD a b e * kD b e c = kD a b e * (-kD b c e) by unfold kD; ring]),
        sg_eq n014 n024 (by linarith [show kD a b e * kD e a c = kD a b e * (kD a c e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.2 ⟨sg_eq n012 n014 (by linarith [show kD a b c * kD a b e = kD a b c * (kD a b e) by unfold kD; ring]),
        sg_eq n012 n124 (by linarith [show kD a b c * kD b c e = kD a b c * (kD b c e) by unfold kD; ring]),
        sg_ne n012 n024 (by linarith [show kD a b c * kD c a e = kD a b c * (-kD a c e) by unfold kD; ring])⟩
  · refine ⟨{a, b, d, e}, by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with h | h | h | h <;> simp [h], by simp [Finset.card_insert_of_notMem, hab, Ne.symm hab, hac, Ne.symm hac, had, Ne.symm had, hae, Ne.symm hae, hbc, Ne.symm hbc, hbd, Ne.symm hbd, hbe, Ne.symm hbe, hcd, Ne.symm hcd, hce, Ne.symm hce, hde, Ne.symm hde], conv4 ?_ ?_ ?_ ?_⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.1 ⟨sg_eq n134 n013 (by linarith [show kD b d e * kD b d a = kD b d e * (kD a b d) by unfold kD; ring]),
        sg_eq n134 n034 (by linarith [show kD b d e * kD d e a = kD b d e * (kD a d e) by unfold kD; ring]),
        sg_ne n134 n014 (by linarith [show kD b d e * kD e b a = kD b d e * (-kD a b e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.2 ⟨sg_ne n034 n013 (by linarith [show kD a d e * kD a d b = kD a d e * (-kD a b d) by unfold kD; ring]),
        sg_eq n034 n134 (by linarith [show kD a d e * kD d e b = kD a d e * (kD b d e) by unfold kD; ring]),
        sg_eq n034 n014 (by linarith [show kD a d e * kD e a b = kD a d e * (kD a b e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.2 ⟨sg_eq n014 n013 (by linarith [show kD a b e * kD a b d = kD a b e * (kD a b d) by unfold kD; ring]),
        sg_ne n014 n134 (by linarith [show kD a b e * kD b e d = kD a b e * (-kD b d e) by unfold kD; ring]),
        sg_eq n014 n034 (by linarith [show kD a b e * kD e a d = kD a b e * (kD a d e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.2 ⟨sg_eq n013 n014 (by linarith [show kD a b d * kD a b e = kD a b d * (kD a b e) by unfold kD; ring]),
        sg_eq n013 n134 (by linarith [show kD a b d * kD b d e = kD a b d * (kD b d e) by unfold kD; ring]),
        sg_ne n013 n034 (by linarith [show kD a b d * kD d a e = kD a b d * (-kD a d e) by unfold kD; ring])⟩
  · refine ⟨{a, c, d, e}, by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with h | h | h | h <;> simp [h], by simp [Finset.card_insert_of_notMem, hab, Ne.symm hab, hac, Ne.symm hac, had, Ne.symm had, hae, Ne.symm hae, hbc, Ne.symm hbc, hbd, Ne.symm hbd, hbe, Ne.symm hbe, hcd, Ne.symm hcd, hce, Ne.symm hce, hde, Ne.symm hde], conv4 ?_ ?_ ?_ ?_⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.1 ⟨sg_eq n234 n023 (by linarith [show kD c d e * kD c d a = kD c d e * (kD a c d) by unfold kD; ring]),
        sg_eq n234 n034 (by linarith [show kD c d e * kD d e a = kD c d e * (kD a d e) by unfold kD; ring]),
        sg_ne n234 n024 (by linarith [show kD c d e * kD e c a = kD c d e * (-kD a c e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.2 ⟨sg_ne n034 n023 (by linarith [show kD a d e * kD a d c = kD a d e * (-kD a c d) by unfold kD; ring]),
        sg_eq n034 n234 (by linarith [show kD a d e * kD d e c = kD a d e * (kD c d e) by unfold kD; ring]),
        sg_eq n034 n024 (by linarith [show kD a d e * kD e a c = kD a d e * (kD a c e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.2 ⟨sg_eq n024 n023 (by linarith [show kD a c e * kD a c d = kD a c e * (kD a c d) by unfold kD; ring]),
        sg_ne n024 n234 (by linarith [show kD a c e * kD c e d = kD a c e * (-kD c d e) by unfold kD; ring]),
        sg_eq n024 n034 (by linarith [show kD a c e * kD e a d = kD a c e * (kD a d e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.2 ⟨sg_eq n023 n024 (by linarith [show kD a c d * kD a c e = kD a c d * (kD a c e) by unfold kD; ring]),
        sg_eq n023 n234 (by linarith [show kD a c d * kD c d e = kD a c d * (kD c d e) by unfold kD; ring]),
        sg_ne n023 n034 (by linarith [show kD a c d * kD d a e = kD a c d * (-kD a d e) by unfold kD; ring])⟩
  · refine ⟨{b, c, d, e}, by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with h | h | h | h <;> simp [h], by simp [Finset.card_insert_of_notMem, hab, Ne.symm hab, hac, Ne.symm hac, had, Ne.symm had, hae, Ne.symm hae, hbc, Ne.symm hbc, hbd, Ne.symm hbd, hbe, Ne.symm hbe, hcd, Ne.symm hcd, hce, Ne.symm hce, hde, Ne.symm hde], conv4 ?_ ?_ ?_ ?_⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.1 ⟨sg_eq n234 n123 (by linarith [show kD c d e * kD c d b = kD c d e * (kD b c d) by unfold kD; ring]),
        sg_eq n234 n134 (by linarith [show kD c d e * kD d e b = kD c d e * (kD b d e) by unfold kD; ring]),
        sg_ne n234 n124 (by linarith [show kD c d e * kD e c b = kD c d e * (-kD b c e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.1.2 ⟨sg_ne n134 n123 (by linarith [show kD b d e * kD b d c = kD b d e * (-kD b c d) by unfold kD; ring]),
        sg_eq n134 n234 (by linarith [show kD b d e * kD d e c = kD b d e * (kD c d e) by unfold kD; ring]),
        sg_eq n134 n124 (by linarith [show kD b d e * kD e b c = kD b d e * (kD b c e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.1.2 ⟨sg_eq n124 n123 (by linarith [show kD b c e * kD b c d = kD b c e * (kD b c d) by unfold kD; ring]),
        sg_ne n124 n234 (by linarith [show kD b c e * kD c e d = kD b c e * (-kD c d e) by unfold kD; ring]),
        sg_eq n124 n134 (by linarith [show kD b c e * kD e b d = kD b c e * (kD b d e) by unfold kD; ring])⟩
    · intro hx
      obtain ⟨g1, g2, g3⟩ := kD_hull hx
      exact C.2 ⟨sg_eq n123 n124 (by linarith [show kD b c d * kD b c e = kD b c d * (kD b c e) by unfold kD; ring]),
        sg_eq n123 n234 (by linarith [show kD b c d * kD c d e = kD b c d * (kD c d e) by unfold kD; ring]),
        sg_ne n123 n134 (by linarith [show kD b c d * kD d b e = kD b c d * (-kD b d e) by unfold kD; ring])⟩
