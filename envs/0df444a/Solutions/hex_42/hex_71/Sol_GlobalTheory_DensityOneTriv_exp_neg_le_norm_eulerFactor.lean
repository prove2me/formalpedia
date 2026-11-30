-- Prove2me | solution 1 for GlobalTheory.DensityOneTriv.exp_neg_le_norm_eulerFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:48:48.853126+00:00
-- url     : https://prove2.me/submissions/f9314d77-71c8-40c0-b9ae-234e96719838

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne
import Theorems.hex_52.hex_33.Thm_GlobalTheory_DensityOneTriv_absNorm_rpow_neg_pos
import Theorems.hex_34.hex_94.Thm_GlobalTheory_DensityOneTriv_absNorm_rpow_neg_lt_one
import Theorems.hex_fa.hex_cf.Thm_GlobalTheory_DensityOneTriv_cpow_eq_xP
import Theorems.hex_93.hex_19.Thm_GlobalTheory_DensityOneTriv_norm_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Host (HChar)
noncomputable section
open GlobalTheory GlobalTheory.DensityOneTriv
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.DensityOneTriv
theorem _root_.solution {ψ : HChar L} (hu : ψ.IsUnitary) {s : ℝ} (hs : 1 < s)
    (P : HeightOneSpectrum (𝓞 L)) :
    Real.exp (-xP s P) ≤ ‖GlobalTheory.CMVal.eulerFactor ψ (s : ℂ) P‖ := by
  have h0 := absNorm_rpow_neg_pos s P
  have h1 := absNorm_rpow_neg_lt_one hs P
  unfold GlobalTheory.CMVal.eulerFactor
  split_ifs with hP
  · rw [cpow_eq_xP, norm_inv]
    set c : ℂ := ((ψ.val P : ℂˣ) : ℂ)
    have hc : ‖c‖ = 1 := norm_val hu P
    have hle : ‖1 - c * ((xP s P : ℝ) : ℂ)‖ ≤ 1 + xP s P := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg h0.le, one_mul]
    have hge : 1 - xP s P ≤ ‖1 - c * ((xP s P : ℝ) : ℂ)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (c * ((xP s P : ℝ) : ℂ))
      rw [norm_one, norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg h0.le, one_mul] at this
      exact this
    have hpos : 0 < ‖1 - c * ((xP s P : ℝ) : ℂ)‖ := by linarith
    rw [Real.exp_neg]
    have he := Real.add_one_le_exp (xP s P)
    exact inv_anti₀ hpos (by linarith)
  · rw [norm_one]
    exact Real.exp_le_one_iff.2 (by linarith)
end GlobalTheory.DensityOneTriv
