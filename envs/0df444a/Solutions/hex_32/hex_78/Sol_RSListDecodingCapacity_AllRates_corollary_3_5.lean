-- Prove2me | solution 1 for RSListDecodingCapacity.AllRates.corollary_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:27:49.519834+00:00
-- url     : https://prove2.me/submissions/24a1ca40-a1c8-4514-98b5-b13c369b9784

import Mathlib
import Definitions.hex_07.hex_c2.Def_RSListDecodingCapacity_AllRates_Simplices
import Theorems.hex_ba.hex_c6.Thm_OAI_PiExponent_DeterminantContradiction_simplex_unit_volume_eq_inv_factorial

namespace RSListDecodingCapacity.AllRates

theorem ms35_unit_volume (n : ℕ) :
    MeasureTheory.volume {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1} =
      ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) := by
  rw [← OAI.PiExponent.DeterminantContradiction.simplex_unit_volume_eq_inv_factorial n,
    ENNReal.ofReal_toReal]
  apply ne_of_lt
  refine lt_of_le_of_lt (MeasureTheory.measure_mono (t := Set.Icc (0 : Fin n → ℝ) 1) ?_) ?_
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    refine ⟨fun i => h0 i, fun i => ?_⟩
    have : x i ≤ ∑ j : Fin n, x j :=
      Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    show x i ≤ 1
    linarith
  · rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)

theorem ms35_prod (n : ℕ) : ∏ i : Fin n, ((i : ℕ) + 1 : ℝ) = (Nat.factorial n : ℝ) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => ((i : ℝ) + 1)) n]
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rfl

end RSListDecodingCapacity.AllRates

open RSListDecodingCapacity.AllRates

theorem solution (d : ℕ) (hd : 1 ≤ d) (z : ℝ) (hz : 0 ≤ z) :
    MeasureTheory.volume (simplexS d z) =
      ENNReal.ofReal (z ^ (d - 1) / ((d - 1).factorial : ℝ) ^ 2) := by
  set n := d - 1 with hn
  set w : Fin n → ℝ := fun i => z / ((i : ℕ) + 1) with hw
  set L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' (Matrix.diagonal w) with hL
  have hLx : ∀ x, L x = fun i => w i * x i := by
    intro x; funext i
    simp [hL, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  set U : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1} with hU
  have hS : simplexS d z = L '' U := by
    ext x
    constructor
    · rintro ⟨h0, h1⟩
      rcases hz.lt_or_eq with hzp | hz0
      · refine ⟨fun i => ((i : ℕ) + 1 : ℝ) * x i / z, ⟨fun i => by
          have := h0 i; positivity, ?_⟩, ?_⟩
        · rw [← Finset.sum_div, div_le_one hzp]; exact h1
        · rw [hLx]; funext i
          simp only [hw]
          field_simp
      · refine ⟨0, ⟨fun i => le_rfl, by simp⟩, ?_⟩
        rw [hLx]; funext i
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (by positivity) (h0 j))).mp
          (le_antisymm (hz0 ▸ h1) (Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (h0 j))))
          i (Finset.mem_univ i)
        have hp : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        have : x i = 0 := by
          rcases mul_eq_zero.mp hall with h | h
          · exact absurd h hp
          · exact h
        simp [this]
    · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
      rw [hLx]
      refine ⟨fun i => mul_nonneg (by simp only [hw]; positivity) (h0 i), ?_⟩
      have : ∀ i : Fin n, ((i : ℕ) + 1 : ℝ) * (w i * u i) = z * u i := by
        intro i; simp only [hw]; field_simp
      simp only [this, ← Finset.mul_sum]
      nlinarith
  rw [hS, MeasureTheory.Measure.addHaar_image_linearMap, ms35_unit_volume, hL,
    LinearMap.det_toLin', Matrix.det_diagonal]
  have hprod : ∏ i : Fin n, w i = z ^ n / (Nat.factorial n : ℝ) := by
    simp only [hw, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ms35_prod]
  rw [hprod, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hn]
  field_simp
