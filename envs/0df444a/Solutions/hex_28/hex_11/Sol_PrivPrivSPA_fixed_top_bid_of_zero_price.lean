-- Prove2me | solution 1 for PrivPrivSPA.fixed_top_bid_of_zero_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:14:29.919483+00:00
-- url     : https://prove2.me/submissions/675c1196-5d63-462a-b1a2-7831c7c3d0f9

import Theorems.hex_82.hex_11.Thm_PrivPrivSPA_min_pair_le_secmax
import Mathlib
open PrivPrivSPA MeasureTheory ProbabilityTheory
theorem solution {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (b : Fin N → Ω → ℝ) (hind : iIndepFun b μ)
    (hpos : ∀ᵐ x ∂μ, ∀ i, 0 ≤ b i x)
    (hzero : ∀ᵐ x ∂μ, secmax (fun i => b i x) = 0) :
    ∃ i, ∀ᵐ x ∂μ, b i x = maxv (fun j => b j x) := by
  classical
  have hz (i j : Fin N) (hij : i ≠ j) :
      μ ((b i) ⁻¹' Set.Ioi 0) = 0 ∨ μ ((b j) ⁻¹' Set.Ioi 0) = 0 := by
    apply mul_eq_zero.mp
    rw [← (hind.indepFun hij).measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi]
    apply measure_mono_null _ (ae_iff.mp hzero)
    intro x hx
    exact ne_of_gt ((lt_min hx.1 hx.2).trans_le (min_pair_le_secmax _ i j hij))
  obtain ⟨i, hi⟩ : ∃ i : Fin N, ∀ j ≠ i, μ ((b j) ⁻¹' Set.Ioi 0) = 0 := by
    by_cases H : ∃ i, μ ((b i) ⁻¹' Set.Ioi 0) ≠ 0
    · obtain ⟨i, hi⟩ := H
      exact ⟨i, fun j hj => (hz i j hj.symm).resolve_left hi⟩
    · exact ⟨⟨0, by omega⟩, fun j _ => by simpa using not_exists.mp H j⟩
  refine ⟨i, ?_⟩
  have hle (j) : ∀ᵐ x ∂μ, j ≠ i → b j x ≤ 0 := by
    by_cases hj : j = i
    · simp [hj]
    · have h := hi j hj
      have ha : ∀ᵐ x ∂μ, ¬ 0 < b j x := ae_iff.mpr (by
        convert h using 2
        ext x
        simp)
      filter_upwards [ha] with x hx using fun _ => le_of_not_gt hx
  filter_upwards [ae_all_iff.mpr hle, hpos] with x hx hp
  let : Nonempty (Fin N) := ⟨i⟩
  apply le_antisymm (le_ciSup (Finite.bddAbove_range (fun j => b j x)) i)
  apply ciSup_le
  intro j
  by_cases hj : j = i
  · simp [hj]
  · exact (hx j hj).trans (hp i)
