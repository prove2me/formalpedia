-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.l2Norm_sqrt_sum_derivative_cutoff_power_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:55:38.945006+00:00
-- url     : https://prove2.me/submissions/e22d12ec-529e-47b3-a871-7147f3d3acc6

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Theorems.hex_71.hex_35.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pdT
import Theorems.hex_f5.hex_84.Thm_GroundTheory_Automorphic_Sobolev_contDiff_weight
import Theorems.hex_26.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_continuous_hsD
import Theorems.hex_f4.hex_55.Thm_GroundTheory_Automorphic_Sobolev_hsD_eq_zero_of_eventuallyEq_zero
import Theorems.hex_f5.hex_31.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_le_of_abs_le
import Theorems.hex_68.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_sum_const_mul_le
import Theorems.hex_90.hex_90.Thm_GroundTheory_Automorphic_Sobolev_memLp_sum_mul
import Theorems.hex_16.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_memLp_two_of_continuous_hasCompactSupport
import Theorems.hex_84.hex_d8.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_hsD_weight_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    (hu_c : HasCompactSupport u) {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {K : ℝ} (hK0 : 0 ≤ K) {L₀ : ℕ}
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L₀ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    {k s j : ℕ} (hjL : j ≤ L₀) (hjs : j + k ≤ s) :
    l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n,
        hsD j (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x ^ 2)) ≤
      ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) * wN χ u (ij.2 + k) := by
  have mem : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous f →
      (∀ x, x ∉ tsupport u → f x = 0) → MemLp f 2 volume := fun hc hz ↦
    memLp_two_of_continuous_hasCompactSupport hc (HasCompactSupport.intro hu_c hz)
  have memg : ∀ q, MemLp (fun x ↦ χ x ^ q * hsD q u x) 2 volume := fun q ↦
    mem ((hχ.continuous.pow q).mul (continuous_hsD hu q)) fun x hx ↦ by
      rw [hsD_eq_zero_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hx), mul_zero]
  have memR : MemLp (fun x ↦ ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
      (χ x ^ (ij.2 + k) * hsD (ij.2 + k) u x)) 2 volume :=
    memLp_sum_mul _ _ _ fun ij _ ↦ memg _
  have hvC : ∀ I : Fin k → Fin n, ContDiff ℝ ∞ (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) :=
    fun I ↦ (contDiff_weight hχ s).mul (contDiff_pdT hu I)
  have hcont : Continuous (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n,
      hsD j (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x ^ 2)) :=
    (continuous_finsetSum _ fun I _ ↦ (continuous_hsD (hvC I) j).pow 2).sqrt
  refine (l2Norm_le_of_abs_le memR hcont.aestronglyMeasurable fun x ↦ ?_).trans
    (l2Norm_sum_const_mul_le _ _ (fun _ _ ↦ by positivity) _ fun ij _ ↦ memg _)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_sum_hsD_weight_le hu hχ h01 hK0 hK hjL hjs x
end GroundTheory.Automorphic.Sobolev
