-- Prove2me | solution 1 for DigitalPrivacy.DataStrategy.proof_thm1_cInv
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:47.873924+00:00
-- url     : https://prove2.me/submissions/c24925ff-1fdf-45e1-9b88-4d1b5950b076

import Mathlib
import Definitions.hex_9b.hex_b9.Def_DigitalPrivacy_DataStrategy_xiOfC
import Definitions.hex_43.hex_fb.Def_DigitalPrivacy_DataStrategy_cInv

open DigitalPrivacy.DataStrategy

private noncomputable def scaledInv (a b d x : ℝ) : ℝ :=
  x * (a * x + b) / (a + d * x)

private theorem scaledInv_properties {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hdisc : 0 ≤ a ^ 2 - b * d) :
    StrictMonoOn (scaledInv a b d) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (scaledInv a b d) := by
  have hden {x : ℝ} (hx : 0 ≤ x) : 0 < a + d * x :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hd hx)
  have slope {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
      (scaledInv a b d y - scaledInv a b d x) / (y - x) =
        a * (a * (x + y) + b + d * x * y) / ((a + d * x) * (a + d * y)) := by
    unfold scaledInv
    rw [div_eq_iff (sub_pos.mpr hxy).ne']
    have hy : 0 ≤ y := hx.trans hxy.le
    field_simp
    ring
  constructor
  · intro x hx y _ hxy
    change 0 ≤ x at hx
    have hy : 0 < y := hx.trans_lt hxy
    apply sub_pos.mp
    apply (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp
    rw [slope hx hxy]
    positivity
  · apply convexOn_of_slope_mono_adjacent (convex_Ici _)
    intro x y z hx hz hxy hyz
    change 0 ≤ x at hx
    change 0 ≤ z at hz
    have hy := hx.trans hxy.le
    rw [slope hx hxy, slope hy hyz, div_le_div_iff₀ (mul_pos (hden hx) (hden hy))
      (mul_pos (hden hy) (hden hz)), ← sub_nonneg]
    convert mul_nonneg (mul_nonneg (mul_nonneg ha.le hdisc) (hden hy).le)
      (sub_nonneg.mpr (hxy.trans hyz).le) using 1
    ring

private theorem scaledInv_root {a b d k t : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hk : 2 * a * k = b - d * t) :
    0 ≤ -k + Real.sqrt (k ^ 2 + t) ∧
    scaledInv a b d (-k + Real.sqrt (k ^ 2 + t)) = t := by
  have hx : 0 ≤ -k + Real.sqrt (k ^ 2 + t) := by
    rw [neg_add_eq_sub]
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right ht))
  have hsq : (-k + Real.sqrt (k ^ 2 + t)) ^ 2 + 2 * k * (-k + Real.sqrt (k ^ 2 + t)) = t := by
    linear_combination Real.sq_sqrt (add_nonneg (sq_nonneg k) ht)
  refine ⟨hx, ?_⟩
  rw [scaledInv, div_eq_iff (add_pos_of_pos_of_nonneg ha (mul_nonneg hd hx)).ne']
  linear_combination a * hsq - (-k + Real.sqrt (k ^ 2 + t)) * hk

theorem solution {β ρ P : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (ha : 0 < P + (1 - P) * ρ) :
    StrictMonoOn (xiOfC β ρ P) (Set.Ici 0) ∧
    ConcaveOn ℝ (Set.Ici 0) (xiOfC β ρ P) ∧
    ∀ ξ C : ℝ, 0 ≤ ξ → 0 ≤ C → (xiOfC β ρ P C = ξ ↔ C = cInv β ρ P ξ) := by
  let a := P + (1 - P) * ρ
  let b := 2 * (1 - P)
  let d := 2 * P * ρ
  change 0 < a at ha
  have hβ := sub_pos.mpr hβ1
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (sub_nonneg.mpr hP1)
  have hd : 0 ≤ d := by unfold d; positivity
  have hdisc : 0 ≤ a ^ 2 - b * d := by
    rw [show a ^ 2 - b * d = (P - (1 - P) * ρ) ^ 2 by unfold a b d; ring]
    exact sq_nonneg _
  obtain ⟨hm, hc⟩ := scaledInv_properties ha hb hd hdisc
  have hroot (C : ℝ) (hC : 0 ≤ C) :
      0 ≤ xiOfC β ρ P C ∧ scaledInv a b d (xiOfC β ρ P C) = C * (1 - β) := by
    apply scaledInv_root ha hd (mul_nonneg hC hβ.le)
    change 2 * a * ((1 - P - P * ρ * C * (1 - β)) / a) = b - d * (C * (1 - β))
    field_simp
    unfold b d
    ring
  refine ⟨?_, ⟨convex_Ici _, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    apply (hm.lt_iff_lt (hroot x hx).1 (hroot y hy).1).mp
    rw [(hroot x hx).2, (hroot y hy).2]
    exact mul_lt_mul_of_pos_right hxy hβ
  · intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    have hz : 0 ≤ u * x + v * y := add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
    have hw := add_nonneg (mul_nonneg hu (hroot x hx).1) (mul_nonneg hv (hroot y hy).1)
    apply (hm.le_iff_le hw (hroot _ hz).1).mp
    refine (hc.2 (hroot x hx).1 (hroot y hy).1 hu hv huv).trans ?_
    simp only [smul_eq_mul, (hroot x hx).2, (hroot y hy).2, (hroot _ hz).2]
    exact le_of_eq (by ring)
  · intro ξ C hξ hC
    have hform : cInv β ρ P ξ = 1 / (1 - β) * scaledInv a b d ξ := by
      unfold cInv
      rw [show 2 * ξ * P * ρ = d * ξ by unfold d; ring]
      rfl
    rw [← hm.eq_iff_eq (hroot C hC).1 hξ, (hroot C hC).2, hform,
      div_mul_eq_mul_div, one_mul, eq_div_iff hβ.ne']
