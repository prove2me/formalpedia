-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.gw_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:30:05.520248+00:00
-- url     : https://prove2.me/submissions/f40dc9fe-f10b-4a3b-9890-ba596dd7ec3e

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_2a.hex_27.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_gw_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB
namespace GlobalTheory.CompanionTheory.ParsC.GaussB
theorem _root_.solution (ε : ℝ) (v w : ℂ) : gw ε v w ≤ 1 := by
  rw [gw_eq, Real.exp_le_one_iff]
  have : 0 ≤ Real.pi * ε ^ 2 * ‖w - v‖ ^ 2 := by positivity
  linarith
end GlobalTheory.CompanionTheory.ParsC.GaussB
