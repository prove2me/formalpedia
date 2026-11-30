-- Prove2me | solution 1 for GlobalTheory.DensityOneTriv.exp_le_norm_eulerFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:39:33.227939+00:00
-- url     : https://prove2.me/submissions/80ff5fd7-51e8-4d36-b3e1-2c5944f0f268

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne
import Theorems.hex_52.hex_33.Thm_GlobalTheory_DensityOneTriv_absNorm_rpow_neg_pos
import Theorems.hex_34.hex_94.Thm_GlobalTheory_DensityOneTriv_absNorm_rpow_neg_lt_one
import Theorems.hex_fa.hex_cf.Thm_GlobalTheory_DensityOneTriv_cpow_eq_xP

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
theorem _root_.solution {ψ : HChar L} {s : ℝ} (hs : 1 < s) {P : HeightOneSpectrum (𝓞 L)}
    (hP : ψ.UnrAt P) (h1 : ψ.val P = 1) :
    Real.exp (xP s P) ≤ ‖GlobalTheory.CMVal.eulerFactor ψ (s : ℂ) P‖ := by
  have h0 := absNorm_rpow_neg_pos s P
  have hl := absNorm_rpow_neg_lt_one hs P
  unfold GlobalTheory.CMVal.eulerFactor
  rw [if_pos hP, cpow_eq_xP, h1, Units.val_one, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  have he := Real.add_one_le_exp (-xP s P)
  calc Real.exp (xP s P) = (Real.exp (-xP s P))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - xP s P)⁻¹ := inv_anti₀ (by linarith) (by linarith)
end GlobalTheory.DensityOneTriv
