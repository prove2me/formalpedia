-- Prove2me | solution 1 for GlobalTheory.LatticeCount.sum_mul_measure_ball_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:21:53.302241+00:00
-- url     : https://prove2.me/submissions/de116e67-2b7f-437a-9516-61356a08d665

import Mathlib
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
import Theorems.hex_78.hex_59.Thm_GlobalTheory_LatticeCount_one_add_norm_rpow_neg_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped ENNReal
open GlobalTheory GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.LatticeCount
theorem _root_.solution [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {s : ℝ} (hs : 0 ≤ s) (Λ : AddSubgroup V) {r : ℝ} (hr : 0 < r)
    (hmin : ∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖) (t : Finset ((Λ : Set V) \ {0} : Set V)) :
    (∑ x ∈ t, ENNReal.ofReal ((1 + ‖(x : V)‖) ^ (-s))) * μ (ball 0 (r / 2)) ≤
      ENNReal.ofReal (2 ^ s) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ := by
  classical
  have hpt : ∀ x ∈ t, ENNReal.ofReal ((1 + ‖(x : V)‖) ^ (-s)) * μ (ball 0 (r / 2)) ≤
      ENNReal.ofReal (2 ^ s) *
        ∫⁻ y in ball (x : V) (r / 2), ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ := by
    intro x _
    rw [← Measure.addHaar_ball_center μ (x : V) (r / 2), ← setLIntegral_const,
      ← lintegral_const_mul' (ENNReal.ofReal (2 ^ s)) _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_ball
    intro y hy
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact one_add_norm_rpow_neg_le hs (hmin _ (SetLike.mem_coe.mp x.2.1) (by simpa using x.2.2)) hy
  have hdisj : Set.PairwiseDisjoint (↑t)
      (fun x : ((Λ : Set V) \ {0} : Set V) => ball (x : V) (r / 2)) := by
    intro a _ b _ hab
    show Disjoint (ball (a : V) (r / 2)) (ball (b : V) (r / 2))
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have hmem : (a : V) - b ∈ Λ :=
      Λ.sub_mem (SetLike.mem_coe.mp a.2.1) (SetLike.mem_coe.mp b.2.1)
    have hne : (a : V) - b ≠ 0 := sub_ne_zero.mpr (fun h => hab (Subtype.ext h))
    linarith [hmin _ hmem hne]
  calc (∑ x ∈ t, ENNReal.ofReal ((1 + ‖(x : V)‖) ^ (-s))) * μ (ball 0 (r / 2))
      = ∑ x ∈ t, ENNReal.ofReal ((1 + ‖(x : V)‖) ^ (-s)) * μ (ball 0 (r / 2)) := by
        rw [Finset.sum_mul]
    _ ≤ ∑ x ∈ t, ENNReal.ofReal (2 ^ s) *
          ∫⁻ y in ball (x : V) (r / 2), ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ :=
        Finset.sum_le_sum hpt
    _ = ENNReal.ofReal (2 ^ s) *
          ∫⁻ y in ⋃ x ∈ t, ball (x : V) (r / 2), ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    _ ≤ ENNReal.ofReal (2 ^ s) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) (zero_le)
end GlobalTheory.LatticeCount
