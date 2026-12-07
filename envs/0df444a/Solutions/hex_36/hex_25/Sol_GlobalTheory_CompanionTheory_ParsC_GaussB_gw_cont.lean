-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.gw_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:14.695177+00:00
-- url     : https://prove2.me/submissions/63fe5c5a-fb55-4df6-ac28-33fc5c1675f8

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv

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
theorem _root_.solution (ε : ℝ) (v : ℂ) : Continuous (gw ε v) := by
  have : gw ε v = fun w => Real.exp (-Real.pi * ε ^ 2 * ‖w - v‖ ^ 2) := rfl
  rw [this]; fun_prop
end GlobalTheory.CompanionTheory.ParsC.GaussB
