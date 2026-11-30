-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.geo_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:01:21.383434+00:00
-- url     : https://prove2.me/submissions/8ae70d30-ae1c-4d2b-af68-50291dc72ee9

import Mathlib
import Definitions.hex_78.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GeomQuarter
import Theorems.hex_a9.hex_96.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_GeometricWindowBounds_geom_quarter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
theorem _root_.solution (S : Finset ℤ) (n0 : ℤ) (hS : ∀ n ∈ S, n0 ≤ n) :
    ∑ n ∈ S, ((4 : ℝ) ^ n)⁻¹ ≤ 4 / 3 * ((4 : ℝ) ^ n0)⁻¹ := by
  have key : ∀ n ∈ S, ((4 : ℝ) ^ n)⁻¹ = ((4 : ℝ) ^ n0)⁻¹ * (1 / 4 : ℝ) ^ (n - n0).toNat := by
    intro n hn
    have e : n = n0 + ((n - n0).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (sub_nonneg.2 (hS n hn))]; ring
    conv_lhs => rw [e]
    rw [zpow_add₀ (by norm_num), zpow_natCast, mul_inv, one_div, inv_pow]
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hinj : Set.InjOn (fun n : ℤ => (n - n0).toNat) S := by
    intro x hx y hy hxy
    have hxy' : (x - n0).toNat = (y - n0).toNat := hxy
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 (hS x hx))
    have h2 := Int.toNat_of_nonneg (sub_nonneg.2 (hS y hy))
    omega
  have hsum : ∑ i ∈ S.image (fun n : ℤ => (n - n0).toNat), (1 / 4 : ℝ) ^ i =
      ∑ n ∈ S, (1 / 4 : ℝ) ^ (n - n0).toNat := Finset.sum_image hinj
  rw [← hsum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ _)
    fun _ _ _ => by positivity).trans (geom_quarter _)
end PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
