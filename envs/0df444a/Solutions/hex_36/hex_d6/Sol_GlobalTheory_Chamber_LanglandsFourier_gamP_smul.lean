-- Prove2me | solution 1 for GlobalTheory.Chamber.LanglandsFourier.gamP_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:57.274942+00:00
-- url     : https://prove2.me/submissions/3d864568-bb90-453b-a2ae-3ad5bd020a2b

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSumStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_89.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonAlternatingSumZero
import Theorems.hex_ac.hex_13.Thm_GlobalTheory_Chamber_LanglandsFourier_tau_smul
import Theorems.hex_c9.hex_a0.Thm_GlobalTheory_Chamber_LanglandsFourier_tauHat_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.LanglandsFourier
variable {k : ℕ}
namespace GlobalTheory.Chamber.LanglandsFourier
theorem _root_.solution (P R : Finset (SV k)) (H : A0 k) {c : ℝ} (hc : 0 < c) : gamP P R 0 (c • H) = gamP P R 0 H := by
  simp only [gamP, sub_zero, tau_smul _ _ _ hc, tauHat_smul _ _ _ hc]
end GlobalTheory.Chamber.LanglandsFourier
