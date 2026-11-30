-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_rpow_third_le_94d9bc54e267
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:21:59.929131+00:00
-- url     : https://prove2.me/submissions/2a389b58-303a-42ad-ad6a-3a1797c8559b

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_37.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Convergence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {t : ℝ} (ht : 0 < t) (hℓ : Real.exp 1 ≤ ell t) (n : ℕ) :
    t ^ (1 / 3 : ℝ) ≤ 2 * (Real.log (ell t) ^ n / ell t) := by
  have hℓ1 : 1 ≤ ell t := (Real.one_le_exp zero_le_one).trans hℓ
  have hℓ0 : 0 < ell t := by linarith
  have hlog : Real.log t = -ell t := by
    rw [ell, Real.log_inv, neg_neg]
  have hL : 1 ≤ Real.log (ell t) := by
    have := Real.log_le_log (Real.exp_pos 1) hℓ
    rwa [Real.log_exp] at this
  have hLn : 1 ≤ Real.log (ell t) ^ n := one_le_pow₀ hL
  have hq := Real.quadratic_le_exp_of_nonneg (x := ell t / 3) (by positivity)
  have hE0 : 0 < Real.exp (ell t / 3) := Real.exp_pos _
  have hE : ell t ≤ 2 * Real.exp (ell t / 3) := by nlinarith [sq_nonneg (ell t - 3 / 2)]
  have h1 : t ^ (1 / 3 : ℝ) = (Real.exp (ell t / 3))⁻¹ := by
    rw [Real.rpow_def_of_pos ht, hlog, ← Real.exp_neg]
    congr 1
    ring
  rw [h1, inv_eq_one_div, div_le_iff₀ hE0]
  have h2 : 1 ≤ 2 * Real.exp (ell t / 3) / ell t := by
    rw [le_div_iff₀ hℓ0]
    linarith
  calc (1 : ℝ) ≤ 2 * Real.exp (ell t / 3) / ell t := h2
    _ ≤ 2 * Real.exp (ell t / 3) / ell t * Real.log (ell t) ^ n :=
        le_mul_of_one_le_right (by positivity) hLn
    _ = 2 * (Real.log (ell t) ^ n / ell t) * Real.exp (ell t / 3) := by ring
end GroundTheory.Heights₂.Heights.AnalyticLimit
