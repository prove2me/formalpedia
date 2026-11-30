-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.integrable_poly_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:06:35.361322+00:00
-- url     : https://prove2.me/submissions/2c734ffc-8ab2-435c-834e-e2603a4ec21f

import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_9c.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_OneAddPowMulExpLe
import Definitions.hex_c9.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineA
import Theorems.hex_0a.hex_3c.Thm_P2M_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_sq_nonneg__1d5208d698db
import Theorems.hex_35.hex_16.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_continuous_sq
import Theorems.hex_3f.hex_53.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_norm_sq_le
import Theorems.hex_d5.hex_58.Thm_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_pow_mul_exp_le
import Theorems.hex_73.hex_84.Thm_UpperTheory_Reformulated_B_P6_r22b_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_pow_mul_exp_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
theorem _root_.solution (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : Fin m → Fin n → ℂ => (1 + sq x) ^ N * Real.exp (-β * sq x)) := by
  set L : ℕ := Module.finrank ℝ (Fin m → Fin n → ℂ) + 1 with hL
  obtain ⟨M, hM⟩ := pow_mul_exp_le (N + L) hβ
  have hint : Integrable (fun x : Fin m → Fin n → ℂ => (1 + ‖x‖) ^ (-((2 * L : ℕ) : ℝ))) :=
    integrable_one_add_norm (by rw [hL]; push_cast; linarith)
  refine (hint.const_mul (2 ^ L * M)).mono' ?_ ?_
  · exact (((continuous_const.add continuous_sq).pow N).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_sq))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    have hs := sq_nonneg' x
    have hb : 0 < (1 + ‖x‖) ^ (2 * L) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hx2 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + sq x) := by
      nlinarith [norm_sq_le x, sq_nonneg (‖x‖ - 1)]
    have hxL : (1 + ‖x‖) ^ (2 * L) ≤ 2 ^ L * (1 + sq x) ^ L := by
      calc (1 + ‖x‖) ^ (2 * L) = ((1 + ‖x‖) ^ 2) ^ L := by rw [pow_mul]
        _ ≤ (2 * (1 + sq x)) ^ L := pow_le_pow_left₀ (by positivity) hx2 L
        _ = 2 ^ L * (1 + sq x) ^ L := mul_pow _ _ _
    have key : (1 + sq x) ^ N * Real.exp (-β * sq x) * (1 + ‖x‖) ^ (2 * L) ≤ 2 ^ L * M := by
      calc (1 + sq x) ^ N * Real.exp (-β * sq x) * (1 + ‖x‖) ^ (2 * L)
          ≤ (1 + sq x) ^ N * Real.exp (-β * sq x) * (2 ^ L * (1 + sq x) ^ L) :=
            mul_le_mul_of_nonneg_left hxL (by positivity)
        _ = 2 ^ L * ((1 + sq x) ^ (N + L) * Real.exp (-β * sq x)) := by ring
        _ ≤ 2 ^ L * M := mul_le_mul_of_nonneg_left (hM _ hs) (by positivity)
    rw [le_mul_inv_iff₀ hb]
    exact key
end PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
