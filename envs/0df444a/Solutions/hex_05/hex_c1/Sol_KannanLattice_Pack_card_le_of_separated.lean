-- Prove2me | solution 1 for KannanLattice.Pack.card_le_of_separated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:55.849368+00:00
-- url     : https://prove2.me/submissions/7cdc16b8-5153-4eda-a19d-e7d65ad7e609

import Mathlib

namespace KannanLattice.Pack

open MeasureTheory Metric

theorem card_le_of_separated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Finset F) (c : F) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hS : ∀ x ∈ S, ‖x - c‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ ((2 * R + δ) / δ) ^ (Module.finrank ℝ F) := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  set μ : Measure F := (Module.finBasis ℝ F).addHaar
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · simp only [h, Finset.card_empty, Nat.cast_zero]
    positivity
  set d := Module.finrank ℝ F
  have hdisj : (S : Set F).PairwiseDisjoint (fun x => ball x (δ / 2)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hz1 hz2 => ?_
    have h1 := hsep x hx y hy hxy
    rw [mem_ball, dist_eq_norm] at hz1 hz2
    have : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith
  have hsub : (⋃ x ∈ S, ball x (δ / 2)) ⊆ ball c (R + δ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := hS x hx
    calc ‖z - c‖ = ‖(z - x) + (x - c)‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖x - c‖ := norm_add_le _ _
      _ < R + δ / 2 := by linarith
  have hmeas := measure_biUnion_finset hdisj (fun x _ => measurableSet_ball) (μ := μ)
  have hle := measure_mono (μ := μ) hsub
  rw [hmeas] at hle
  have hball : ∀ x : F, ∀ r : ℝ, 0 < r → μ (ball x r) = ENNReal.ofReal (r ^ d) * μ (ball 0 1) :=
    fun x r hr => Measure.addHaar_ball_of_pos μ x hr
  have hpos : 0 < μ (ball (0 : F) 1) := measure_ball_pos μ _ one_pos
  have hfin : μ (ball (0 : F) 1) ≠ ⊤ := measure_ball_lt_top.ne
  simp only [hball _ _ (half_pos hδ), Finset.sum_const, nsmul_eq_mul] at hle
  rw [hball c (R + δ / 2) (by positivity)] at hle
  rw [← mul_assoc] at hle
  have hle2 := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle2
  have hq : ((2 * R + δ) / δ) ^ d = (R + δ / 2) ^ d / (δ / 2) ^ d := by
    rw [← div_pow]; congr 1; field_simp
  rw [hq, le_div_iff₀ (by positivity)]
  exact hle2

end KannanLattice.Pack

theorem solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Finset F) (c : F) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hS : ∀ x ∈ S, ‖x - c‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ ((2 * R + δ) / δ) ^ (Module.finrank ℝ F) :=
  KannanLattice.Pack.card_le_of_separated S c R δ hR hδ hS hsep
