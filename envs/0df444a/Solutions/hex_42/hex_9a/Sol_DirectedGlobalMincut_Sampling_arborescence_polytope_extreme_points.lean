-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_extreme_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:05:42.865432+00:00
-- url     : https://prove2.me/submissions/60ed2055-58bf-4c14-aa59-bc1d27c16ecb

import Mathlib
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) :
    (arborescencePolytope G r).extremePoints ℝ = {x | ∃ T, IsTree G r T ∧ x = incidence T} := by
  ext x
  constructor
  · intro hx
    exact extremePoints_convexHull_subset hx
  · rintro ⟨T, hT, rfl⟩
    rw [mem_extremePoints]
    refine ⟨subset_convexHull ℝ _ ⟨T, hT, rfl⟩, fun y hy z hz hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hyz⟩ := hseg
    have vy := (arborescence_polytope_valid G r y hy).1
    have vz := (arborescence_polytope_valid G r z hz).1
    have key : ∀ e, y e = incidence T e ∧ z e = incidence T e := by
      intro e
      have he := congrFun hyz e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
      obtain ⟨y0, y1⟩ := vy e
      obtain ⟨z0, z1⟩ := vz e
      by_cases hT' : e ∈ T
      · simp only [incidence, hT', if_true] at he ⊢
        have h1 : a * (1 - y e) + b * (1 - z e) = 0 := by linear_combination hab - he
        have h2 : 0 ≤ a * (1 - y e) := mul_nonneg ha.le (by linarith)
        have h3 : 0 ≤ b * (1 - z e) := mul_nonneg hb.le (by linarith)
        have h4 : a * (1 - y e) = 0 := by linarith
        have h5 : b * (1 - z e) = 0 := by linarith
        rcases mul_eq_zero.1 h4 with h | h
        · linarith
        rcases mul_eq_zero.1 h5 with h' | h'
        · linarith
        constructor <;> linarith
      · simp only [incidence, hT', if_false] at he ⊢
        have h2 : 0 ≤ a * y e := mul_nonneg ha.le y0
        have h3 : 0 ≤ b * z e := mul_nonneg hb.le z0
        have h4 : a * y e = 0 := by linarith
        have h5 : b * z e = 0 := by linarith
        rcases mul_eq_zero.1 h4 with h | h
        · linarith
        rcases mul_eq_zero.1 h5 with h' | h'
        · linarith
        exact ⟨h, h'⟩
    exact ⟨funext fun e => (key e).1, funext fun e => (key e).2⟩
