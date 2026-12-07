-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.ePow_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T09:53:57.276902+00:00
-- url     : https://prove2.me/submissions/7ba988cb-e9e9-4b06-89ec-1f3c4a8dc269

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (a : ℝ) {t : F} (ht : t ≠ 0) :
    ePow a t = ENNReal.ofReal ((modulus t : ℝ) ^ a) := by
  simp [ePow, ht]
