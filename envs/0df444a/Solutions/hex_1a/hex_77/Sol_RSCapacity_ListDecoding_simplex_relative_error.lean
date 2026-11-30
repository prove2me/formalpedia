-- Prove2me | solution 1 for RSCapacity.ListDecoding.simplex_relative_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:51:18.967625+00:00
-- url     : https://prove2.me/submissions/176c2b86-ee75-4878-aabb-3472916365bd

import Mathlib
import Definitions.hex_93.hex_d7.Def_RSCapacity_ListDecoding_Counting
import Theorems.hex_ba.hex_57.Thm_OAI_PiExponent_DeterminantContradiction_weighted_simplex_volume_bounds
import Theorems.hex_2d.hex_10.Thm_OAI_PiExponent_DeterminantContradiction_weighted_simplex_region_volume

open RSCapacity.ListDecoding

theorem ms42_pow_le (a : ℝ) (ha : 0 ≤ a) :
    ∀ n : ℕ, (n : ℝ) * a ≤ 1 → (1 + a) ^ n ≤ 1 + n * a + n * (n - 1) * a ^ 2 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
      intro h
      push_cast at h ⊢
      have h1 : (n : ℝ) * a ≤ 1 := by nlinarith
      have h2 : ((n : ℝ) - 1) * a ≤ 1 := by nlinarith
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have := ih h1
      have hpos : 0 ≤ 1 + a := by linarith
      calc (1 + a) ^ (n + 1) = (1 + a) ^ n * (1 + a) := pow_succ _ _
        _ ≤ (1 + n * a + n * (n - 1) * a ^ 2) * (1 + a) := mul_le_mul_of_nonneg_right this hpos
        _ = 1 + (n + 1) * a + n * n * a ^ 2 + n * (((n:ℝ) - 1) * a) * a ^ 2 := by ring
        _ ≤ 1 + (n + 1) * a + n * n * a ^ 2 + n * 1 * a ^ 2 := by
            have : (n:ℝ) * (((n:ℝ) - 1) * a) ≤ n * 1 := mul_le_mul_of_nonneg_left h2 hn
            nlinarith [sq_nonneg a]
        _ = 1 + (n + 1) * a + (n + 1) * (n + 1 - 1) * a ^ 2 := by ring

theorem ms42_sum (d : ℕ) : ∑ i : Fin d, (((i.val + 1 : ℕ) : ℝ)) = (d : ℝ) * (d + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((i + 1 : ℕ) : ℝ))) d]
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 0 < d → ∀ W : ℝ,
      0 < W → c * (d : ℝ) ^ 4 ≤ W →
      |((latticeSimplex d W).card : ℝ) - simplexVolume d W| ≤
        simplexVolume d W * (d : ℝ) ^ 3 / W := by
  refine ⟨2, by norm_num, fun d hd W hW hcW => ?_⟩
  set w : Fin d → ℝ := fun i => (((i.val + 1 : ℕ) : ℝ)) with hwdef
  have hw : ∀ i, 0 < w i := fun i => by simp only [hwdef]; positivity
  have hb := OAI.PiExponent.DeterminantContradiction.weighted_simplex_volume_bounds d w W hw hW.le
  have hv := OAI.PiExponent.DeterminantContradiction.weighted_simplex_region_volume d w W hw hW.le
  have hcard : latticeSimplex d W = OAI.PiExponent.realWeightedSimplex w W := rfl
  have hvol : simplexVolume d W = W ^ d / ((Nat.factorial d : ℝ) * ∏ i : Fin d, w i) := hv
  rw [hcard, hvol]
  set D : ℝ := (Nat.factorial d : ℝ) * ∏ i : Fin d, w i with hD
  have hDpos : 0 < D := by
    have : 0 < ∏ i : Fin d, w i := Finset.prod_pos (fun i _ => hw i)
    positivity
  set S : ℝ := ∑ i : Fin d, w i with hS
  have hSv : S = (d : ℝ) * (d + 1) / 2 := ms42_sum d
  set N : ℝ := ((OAI.PiExponent.realWeightedSimplex w W).card : ℝ)
  obtain ⟨hlo, hhi⟩ := hb
  set x : ℝ := (d : ℝ) with hx
  have hx1 : 1 ≤ x := by simp only [hx]; exact_mod_cast hd
  set a : ℝ := S / W with ha
  have ha0 : 0 ≤ a := by rw [ha, hSv]; positivity
  have hx3 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  -- x a ≤ 1
  have hxa : x * a ≤ 1 := by
    rw [ha, hSv, ← mul_div_assoc, div_le_one hW]
    have : x * (x * (x + 1) / 2) ≤ x ^ 3 := by nlinarith
    linarith
  -- a² ≤ x / (2W) in the form a * a * W ≤ x / 2
  have haa : x * (x + 1) ^ 2 ≤ 2 * W := by
    have h1 : (x + 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h2 : x * (x + 1) ^ 2 ≤ x * (4 * x ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith
  have hkey : (1 + a) ^ d - 1 ≤ x ^ 3 / W := by
    have hp := ms42_pow_le a ha0 d hxa
    rw [← hx] at hp
    have h2 : x * a + x * (x - 1) * a ^ 2 ≤ x ^ 3 / W := by
      rw [le_div_iff₀ hW, ha, hSv]
      have hW' : W ≠ 0 := hW.ne'
      have e1 : (x * (x * (x + 1) / 2 / W) + x * (x - 1) * (x * (x + 1) / 2 / W) ^ 2) * W
          = x * (x * (x + 1) / 2) + x * (x - 1) * (x ^ 2 * (x + 1) ^ 2 / 4) / W := by
        field_simp; ring
      rw [e1]
      have e2 : x * (x - 1) * (x ^ 2 * (x + 1) ^ 2 / 4) / W ≤ x * (x - 1) * (x / 2) := by
        rw [div_le_iff₀ hW]
        have hxm : 0 ≤ x * (x - 1) := by nlinarith
        have : x ^ 2 * (x + 1) ^ 2 / 4 ≤ x / 2 * W := by nlinarith
        calc x * (x - 1) * (x ^ 2 * (x + 1) ^ 2 / 4) ≤ x * (x - 1) * (x / 2 * W) :=
              mul_le_mul_of_nonneg_left this hxm
          _ = x * (x - 1) * (x / 2) * W := by ring
      nlinarith
    linarith
  have hWS : (W + S) ^ d = W ^ d * (1 + a) ^ d := by
    rw [← mul_pow]; congr 1; rw [ha]; field_simp
  have hge : W ^ d / D ≤ N := hlo
  have hle : N ≤ (W + S) ^ d / D := hhi
  rw [abs_of_nonneg (by linarith)]
  have hWd : 0 ≤ W ^ d := by positivity
  calc N - W ^ d / D ≤ (W + S) ^ d / D - W ^ d / D := by linarith
    _ = W ^ d * ((1 + a) ^ d - 1) / D := by rw [hWS]; ring
    _ ≤ W ^ d * (x ^ 3 / W) / D := by
        apply div_le_div_of_nonneg_right _ hDpos.le
        exact mul_le_mul_of_nonneg_left hkey hWd
    _ = W ^ d / D * x ^ 3 / W := by ring
