-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas.absc_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:45.208485+00:00
-- url     : https://prove2.me/submissions/77bfefce-b6fd-4877-8154-53a98a1faefa

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_2a.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealIntegrands
import Theorems.hex_f2.hex_72.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_cR
import Theorems.hex_13.hex_78.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Meas_det_m

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
variable {α : Type*} [MeasurableSpace α]
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
theorem _root_.solution {A : α → Mt} (hA : MM A) (c : ℂ) :
    Measurable fun a => ((|(A a).det| : ℝ) : ℂ) ^ c :=
  (cR (det_m hA).abs).pow_const c
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
