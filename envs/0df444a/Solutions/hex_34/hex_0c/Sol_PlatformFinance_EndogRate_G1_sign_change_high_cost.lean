-- Prove2me | solution 1 for PlatformFinance.EndogRate.G1_sign_change_high_cost
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:45:19.04959+00:00
-- url     : https://prove2.me/submissions/d9bdca65-9bbe-4dbf-a19d-387a6f206c40

import Mathlib
import Definitions.hex_98.hex_2f.Def_PlatformFinance_EndogRate_Model

open PlatformFinance.EndogRate

theorem solution (a φ c rf : ℝ) (ha : 0 < a) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hc : 0 < c) (hrf : 0 ≤ rf) (hprof : c * (1 + rf) < (1 - φ) * a) (hcost : cbar a φ rf < c) :
    ∃ r7 : ℝ, -1 < r7 ∧ r7 < rf ∧
      (∀ r : ℝ, -1 < r → r ≤ r7 → 0 ≤ G1 a φ c rf r) ∧
      ∀ r : ℝ, r7 < r → r ≤ rf → G1 a φ c rf r < 0 := by
  have hψ : 0 < 1 - φ := by linarith
  have hR : 0 < 1 + rf := by linarith
  set K := a ^ 2 * (1 - φ) ^ 3 * (1 + rf) with hK
  have hKpos : 0 < K := by positivity
  -- u0² G(r) + (u - u0)(c²(2-φ)u²u0² + K(u+u0)) = u² G(s), with u = 1+r, u0 = 1+s
  have key : ∀ r s : ℝ, (1 + s) ^ 2 * G1 a φ c rf r
      + ((1 + r) - (1 + s)) * (c ^ 2 * (2 - φ) * (1 + r) ^ 2 * (1 + s) ^ 2
        + K * ((1 + r) + (1 + s))) = (1 + r) ^ 2 * G1 a φ c rf s := by
    intro r s; simp only [G1, hK]; ring
  have hm1 : G1 a φ c rf (-1) = K := by simp only [G1, hK]; ring
  have hcost' : a * (1 - φ) ^ 2 < c * (1 + rf) := by
    unfold cbar at hcost; rwa [div_lt_iff₀ hR] at hcost
  have hrfneg : G1 a φ c rf rf < 0 := by
    have e : G1 a φ c rf rf =
        -((1 + rf) * (a * (1 - φ) + c * (1 + rf)) * (c * (1 + rf) - a * (1 - φ) ^ 2)) := by
      simp only [G1]; ring
    rw [e]
    have h1 : 0 < c * (1 + rf) - a * (1 - φ) ^ 2 := by linarith
    have h2 : 0 < a * (1 - φ) + c * (1 + rf) := by positivity
    have := mul_pos (mul_pos hR h2) h1
    linarith
  have hcont : ContinuousOn (G1 a φ c rf) (Set.Icc (-1) rf) := by
    unfold G1; fun_prop
  obtain ⟨r0, ⟨hr0a, hr0b⟩, hr0⟩ :=
    intermediate_value_Icc' (by linarith : (-1 : ℝ) ≤ rf) hcont
      (show (0 : ℝ) ∈ Set.Icc (G1 a φ c rf rf) (G1 a φ c rf (-1)) from
        ⟨hrfneg.le, by rw [hm1]; exact hKpos.le⟩)
  have hne1 : r0 ≠ -1 := by rintro rfl; rw [hm1] at hr0; linarith
  have hne2 : r0 ≠ rf := by rintro rfl; linarith
  have hs : 0 < 1 + r0 := by
    have : -1 < r0 := lt_of_le_of_ne hr0a (Ne.symm hne1); linarith
  refine ⟨r0, lt_of_le_of_ne hr0a (Ne.symm hne1), lt_of_le_of_ne hr0b hne2, ?_, ?_⟩
  · intro r hr hrr
    have k := key r r0
    rw [hr0, mul_zero] at k
    have hu : 0 < 1 + r := by linarith
    have hpos : 0 < c ^ 2 * (2 - φ) * (1 + r) ^ 2 * (1 + r0) ^ 2 + K * ((1 + r) + (1 + r0)) := by
      have : 0 < 2 - φ := by linarith
      positivity
    have hs2 : 0 < (1 + r0) ^ 2 := by positivity
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (1 + r0) - (1 + r)) hpos.le]
  · intro r hr hrr
    have k := key r r0
    rw [hr0, mul_zero] at k
    have hu : 0 < 1 + r := by linarith
    have hpos : 0 < c ^ 2 * (2 - φ) * (1 + r) ^ 2 * (1 + r0) ^ 2 + K * ((1 + r) + (1 + r0)) := by
      have : 0 < 2 - φ := by linarith
      positivity
    have hs2 : 0 < (1 + r0) ^ 2 := by positivity
    nlinarith [mul_pos (by linarith : (0:ℝ) < (1 + r) - (1 + r0)) hpos]
