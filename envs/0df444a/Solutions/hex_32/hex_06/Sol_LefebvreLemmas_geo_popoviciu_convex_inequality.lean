-- Prove2me | solution 1 for LefebvreLemmas.geo_popoviciu_convex_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:51:44.087565+00:00
-- url     : https://prove2.me/submissions/6daccf50-fcca-4e4e-9b0d-97bae9242819

import Mathlib

set_option autoImplicit false

private theorem chord {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {a p b : ℝ} (hap : a ≤ p) (hpb : p ≤ b) :
    (b - a) * f p ≤ (b - p) * f a + (p - a) * f b := by
  rcases eq_or_lt_of_le (hap.trans hpb) with h | h
  · have h1 : p = a := le_antisymm (h ▸ hpb) hap
    subst h1
    subst h
    simp
  · have hba : 0 < b - a := by linarith
    have hc := hf.2 (Set.mem_univ a) (Set.mem_univ b)
      (div_nonneg (by linarith : (0 : ℝ) ≤ b - p) hba.le)
      (div_nonneg (by linarith : (0 : ℝ) ≤ p - a) hba.le)
      (by rw [← add_div, div_eq_one_iff_eq hba.ne']; ring)
    have hp : ((b - p) / (b - a)) • a + ((p - a) / (b - a)) • b = p := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [hp] at hc
    simp only [smul_eq_mul] at hc
    calc (b - a) * f p ≤ (b - a) * ((b - p) / (b - a) * f a + (p - a) / (b - a) * f b) :=
          mul_le_mul_of_nonneg_left hc hba.le
      _ = (b - p) * f a + (p - a) * f b := by field_simp

private theorem popoKey {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x y z : ℝ)
    (hx : x ≤ (x + y + z) / 3) (hy : y ≤ (x + y + z) / 3) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  have hxy : 2 * f ((x + y) / 2) ≤ f x + f y := by
    have hc := hf.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    rw [show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at hc
    linarith
  rcases eq_or_lt_of_le (show (x + y + z) / 3 ≤ z by linarith) with hsz | hsz
  · have hx' : x = z := by linarith
    have hy' : y = z := by linarith
    rw [hx', hy'] at hxy ⊢
    rw [show (z + z) / 2 = z by ring, show (z + z + z) / 3 = z by ring] at *
    linarith
  · have hzs : 0 < z - (x + y + z) / 3 := by linarith
    have hp := chord hf (show (x + y + z) / 3 ≤ (z + x) / 2 by linarith)
      (show (z + x) / 2 ≤ z by linarith)
    have hq := chord hf (show (x + y + z) / 3 ≤ (y + z) / 2 by linarith)
      (show (y + z) / 2 ≤ z by linarith)
    have hsum : (z - (x + y + z) / 3) * (f ((z + x) / 2) + f ((y + z) / 2)) ≤
        (z - (x + y + z) / 3) * (3 / 2 * f ((x + y + z) / 3) + 1 / 2 * f z) := by
      calc (z - (x + y + z) / 3) * (f ((z + x) / 2) + f ((y + z) / 2))
          = (z - (x + y + z) / 3) * f ((z + x) / 2) + (z - (x + y + z) / 3) * f ((y + z) / 2) := by
            ring
        _ ≤ _ := add_le_add hp hq
        _ = _ := by ring
    have := le_of_mul_le_mul_left hsum hzs
    linarith

theorem solution {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x y z : ℝ) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  have hg : ConvexOn ℝ Set.univ (fun t => f (-t)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    have h := hf.2 (Set.mem_univ (-u)) (Set.mem_univ (-v)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [show -(a * u + b * v) = a * -u + b * -v by ring]
    exact h
  have N : ∀ a b c : ℝ, (a + b + c) / 3 ≤ a → (a + b + c) / 3 ≤ b →
      2 * (f ((a + b) / 2) + f ((b + c) / 2) + f ((c + a) / 2)) ≤
        f a + f b + f c + 3 * f ((a + b + c) / 3) := by
    intro a b c ha hb
    have h := popoKey hg (-a) (-b) (-c) (by linarith) (by linarith)
    simp only [show -((-a + -b) / 2) = (a + b) / 2 by ring, show -((-b + -c) / 2) = (b + c) / 2 by ring,
      show -((-c + -a) / 2) = (c + a) / 2 by ring, show -((-a + -b + -c) / 3) = (a + b + c) / 3 by ring,
      neg_neg] at h
    exact h
  have P : ∀ a b c : ℝ, a ≤ (a + b + c) / 3 → b ≤ (a + b + c) / 3 →
      2 * (f ((a + b) / 2) + f ((b + c) / 2) + f ((c + a) / 2)) ≤
        f a + f b + f c + 3 * f ((a + b + c) / 3) := fun a b c => popoKey hf a b c
  have e1 : (y + z + x) / 3 = (x + y + z) / 3 := by ring
  have e2 : (z + x + y) / 3 = (x + y + z) / 3 := by ring
  rcases le_total x ((x + y + z) / 3) with hx | hx <;>
    rcases le_total y ((x + y + z) / 3) with hy | hy <;>
    rcases le_total z ((x + y + z) / 3) with hz | hz
  all_goals first
    | exact P x y z hx hy
    | (have h := P y z x (by linarith) (by linarith); rw [e1] at h; linarith)
    | (have h := P z x y (by linarith) (by linarith); rw [e2] at h; linarith)
    | exact N x y z hx hy
    | (have h := N y z x (by linarith) (by linarith); rw [e1] at h; linarith)
    | (have h := N z x y (by linarith) (by linarith); rw [e2] at h; linarith)
