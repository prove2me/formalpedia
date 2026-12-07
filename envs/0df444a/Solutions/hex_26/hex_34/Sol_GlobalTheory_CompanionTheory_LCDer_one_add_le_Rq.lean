-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.one_add_le_Rq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:32.266671+00:00
-- url     : https://prove2.me/submissions/42d5e997-4a90-406e-8e81-6f2c4c5abef7

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_35.hex_23.Thm_GlobalTheory_CompanionTheory_LCDer_one_le_bI
import Theorems.hex_4a.hex_26.Thm_GlobalTheory_CompanionTheory_LCDer_norm_le_Rq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution {M M' : complexMatrix3} (h : M' ∈ nb M) (X : E5) : 1 + ‖X‖ ≤ bI M * (1 + ‖Rq M' X‖) := by
  have h1 := norm_le_Rq h X
  have h2 := one_le_bI M
  nlinarith
end GlobalTheory.CompanionTheory.LCDer
