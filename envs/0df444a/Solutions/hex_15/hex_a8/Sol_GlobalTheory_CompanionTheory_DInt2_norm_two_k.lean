-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.norm_two_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:05.804277+00:00
-- url     : https://prove2.me/submissions/e3d05ff7-c6f7-4753-8a90-984ce69eed7e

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
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) : ‖(2 * (k : ℂ) - 1)‖ ≤ 2 * k := by
  have : (2 * (k : ℂ) - 1) = ((2 * (k : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith
end GlobalTheory.CompanionTheory.DInt2
