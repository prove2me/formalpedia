-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.integrable_inv_one_add_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:40.110499+00:00
-- url     : https://prove2.me/submissions/7a198e80-2642-42c5-8421-952d1e272f6f

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
section Plancherel
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
end Plancherel
section Symbol
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Symbol
section Helpers
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
end Helpers
section Estimate
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Estimate
section Pointwise
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
private theorem one_add_pow_le (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    (1 + s) ^ k ≤ 2 ^ k * (1 + s ^ k) := by
  rcases le_total s 1 with h | h
  · calc (1 + s) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + s ^ k) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + s) ^ k ≤ (2 * s) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * s ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + s ^ k) := by gcongr; linarith
end Pointwise
end
end GroundTheory.Automorphic.Sobolev
end

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {σ : ℕ} (hσ : n < 2 * σ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ σ)⁻¹) := by
  have hr : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℕ) : ℝ) < ((2 * σ : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hσ
  refine ((integrable_one_add_norm hr).const_mul ((2 : ℝ) ^ (2 * σ))).mono' ?_
    (ae_of_all _ fun ξ ↦ ?_)
  · exact (Continuous.inv₀ (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
      1 + ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ σ) fun ξ ↦ by positivity).aestronglyMeasurable
  · have h2π : 1 ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hW : ‖ξ‖ ^ (2 * σ) ≤ ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ σ := by
      rw [pow_mul, mul_pow]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h2π)
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hpos : 0 < (1 + ‖ξ‖) ^ (2 * σ) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_le_iff₀ (by positivity)]
    have key : (1 + ‖ξ‖) ^ (2 * σ) ≤ 2 ^ (2 * σ) * (1 + ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ σ) :=
      calc (1 + ‖ξ‖) ^ (2 * σ) ≤ 2 ^ (2 * σ) * (1 + ‖ξ‖ ^ (2 * σ)) :=
            one_add_pow_le _ (norm_nonneg _) _
        _ ≤ 2 ^ (2 * σ) * (1 + ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ σ) := by gcongr
    exact key.trans_eq (mul_comm _ _)
end GroundTheory.Automorphic.Sobolev
