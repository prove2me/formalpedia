-- Prove2me | solution 1 for GlobalTheory.ConvSer.nMul_coeff_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:30:46.91832+00:00
-- url     : https://prove2.me/submissions/f16aeabd-13c6-4e00-a00a-0c981f26df4b

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Theorems.hex_d2.hex_e1.Thm_GlobalTheory_ConvSer_nMul_constantCoeff
import Theorems.hex_4d.hex_ec.Thm_GlobalTheory_ConvSer_coeff_one_formalGroup_subst
import Theorems.hex_ac.hex_da.Thm_GlobalTheory_ConvSer_nMul_succ
import Theorems.hex_b6.hex_5d.Thm_GlobalTheory_ConvSer_nMul_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer
open MvPowerSeries Finsupp
namespace GlobalTheory.ConvSer
theorem _root_.solution {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    PowerSeries.coeff 1 (nMul F n) = (n : R) := by
  induction n with
  | zero => simp [nMul_zero]
  | succ n ih =>
    rw [nMul_succ, coeff_one_formalGroup_subst F (nMul_constantCoeff F n)
      PowerSeries.constantCoeff_X, ih]
    simp
end GlobalTheory.ConvSer
