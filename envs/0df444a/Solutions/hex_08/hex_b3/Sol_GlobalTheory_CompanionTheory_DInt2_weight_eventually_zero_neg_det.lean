-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.weight_eventually_zero_neg_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:35:51.98994+00:00
-- url     : https://prove2.me/submissions/f69f7682-8adb-491e-b7f9-8dd7dfe150d4

import Mathlib
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_63.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmicStatement
import Definitions.hex_04.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBoundsStatement
import Definitions.hex_bb.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBoundStatement
import Definitions.hex_f3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondWeightIntegralBound
import Theorems.hex_50.hex_74.Thm_GlobalTheory_CompanionTheory_DInt2_isOpen_neg
import Theorems.hex_52.hex_ba.Thm_GlobalTheory_CompanionTheory_DInt2_weight_zero_not_pos_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.LR Ad3.LR.DTr Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2
namespace GlobalTheory.CompanionTheory.DInt2
theorem _root_.solution (k : ℕ) (h : M22) (hd : (Matrix.of h).det < 0) : w0 k =ᶠ[𝓝 h] 0 := by
  filter_upwards [isOpen_neg.mem_nhds hd] with x hx
  exact weight_zero_not_pos_det k x (not_lt.2 (le_of_lt hx))
end GlobalTheory.CompanionTheory.DInt2
