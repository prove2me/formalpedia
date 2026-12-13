-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LFunction_le_of_half_le_re
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:53.289024+00:00
-- url     : https://prove2.me/submissions/aa4cac04-acd4-4336-baec-8ba43217cd6e

import Mathlib
import Definitions.hex_64.hex_4b.Def_EH_LFunctionStrip
import Theorems.hex_d4.hex_e8.Thm_ElliottHalberstam_norm_sum_periodic_Ico_add_le
import Theorems.hex_10.hex_a9.Thm_ElliottHalberstam_LFunction_eq_stripSeries

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

/-- A `q`-periodic sequence of mean zero and absolute value at most `1` has all partial sums at
most `q`. -/
theorem norm_sum_periodic_Ico_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0)
    (h1 : ∀ i, ‖f i‖ ≤ 1) (a b : ℕ) : ‖∑ n ∈ Ico a b, f (n : ZMod q)‖ ≤ q := by
  by_cases hab : a ≤ b
  · have h := norm_sum_periodic_Ico_add_le f h0 h1 a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    exact Nat.cast_nonneg q

end Periodic

section Main

variable {q : ℕ} [NeZero q]

end Main

end ElliottHalberstam
end

section
open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

theorem norm_periodicSum_le (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    (n : ℕ) : ‖periodicSum Φ n‖ ≤ q :=
  norm_sum_periodic_Ico_le Φ h0 h1 1 (n + 1)

theorem norm_cpowDiff_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖cpowDiff n s‖ ≤ ‖s‖ * (n : ℝ) ^ (-(1 + δ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hder : ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      HasDerivWithinAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1))
        (Set.Icc (n : ℝ) (n + 1)) u := by
    intro u hu
    have hu0 : 0 < u := hn0.trans_le hu.1
    have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
      (Or.inl (by simpa using hu0))).comp_ofReal
    exact (by simpa using h :
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      ‖-s * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-(1 + δ)) := by
    intro u hu
    have hu1 : 1 ≤ u := hn1.trans hu.1
    have hu0 : 0 < u := by linarith
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc u ^ (-s - 1).re ≤ u ^ (-(1 + δ)) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by
            simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith)
      _ ≤ (n : ℝ) ^ (-(1 + δ)) :=
          Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith) hn0 hu0 hu.1
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) hder hbd
    (convex_Icc _ _) (x := (n : ℝ)) (y := (n : ℝ) + 1) ⟨le_rfl, by linarith⟩
    ⟨by linarith, le_rfl⟩
  have h1 : ‖(n : ℝ) + 1 - (n : ℝ)‖ = 1 := by simp
  rw [h1, mul_one] at key
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have e2 : (((n : ℝ)) : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
  rw [e1, e2] at key
  rw [cpowDiff, norm_sub_rev]
  exact key

theorem norm_stripTerm_le (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) (n : ℕ) :
    ‖periodicSum Φ (n + 1) * cpowDiff (n + 1) s‖
      ≤ q * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_periodicSum_le Φ h0 h1 _) (norm_cpowDiff_le hδ hs (by omega))
    (norm_nonneg _) (Nat.cast_nonneg q)

theorem summable_succ_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))

theorem norm_stripSeries_le (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) :
    ‖stripSeries Φ s‖ ≤ q * ‖s‖ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) :=
  tsum_of_norm_bounded ((summable_succ_rpow hδ).hasSum.mul_left (q * ‖s‖))
    (fun n ↦ norm_stripTerm_le Φ h0 h1 hδ hs n)

end ElliottHalberstam
end

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution :
    ∃ K > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (Φ : ZMod q → ℂ), ∑ i, Φ i = 0 → (∀ i, ‖Φ i‖ ≤ 1) →
      ∀ s : ℂ, 1 / 2 ≤ s.re → ‖ZMod.LFunction Φ s‖ ≤ K * q * ‖s‖ := by
  have hK : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + 1 / 2 : ℝ)) :=
    tsum_nonneg fun n ↦ by positivity
  refine ⟨∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + 1 / 2 : ℝ)) + 1, by linarith,
    fun q _ Φ h0 h1 s hs ↦ ?_⟩
  rw [LFunction_eq_stripSeries Φ h0 h1 (by linarith)]
  refine (norm_stripSeries_le Φ h0 h1 (by norm_num) hs).trans ?_
  have : 0 ≤ (q : ℝ) * ‖s‖ := by positivity
  nlinarith
