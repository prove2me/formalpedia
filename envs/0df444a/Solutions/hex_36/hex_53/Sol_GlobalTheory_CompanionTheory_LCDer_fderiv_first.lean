-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.fderiv_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:05.637084+00:00
-- url     : https://prove2.me/submissions/8dbd1a33-1bfc-47d0-b65d-ba768de870f9

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_b8.hex_99.Thm_GlobalTheory_CompanionTheory_LCDer_expand_first
import Theorems.hex_c9.hex_bd.Thm_GlobalTheory_CompanionTheory_LCDer_wirt_term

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
theorem _root_.solution (D : E5 →L[ℝ] ℂ) (v : M23) : D (v, 0) = ∑ r, ∑ c,
    (v r c * ((2 : ℂ)⁻¹ * (D (eU 1 r c) - Complex.I * D (eU Complex.I r c))) +
      (starRingEnd ℂ) (v r c) * ((2 : ℂ)⁻¹ * (D (eU 1 r c) + Complex.I * D (eU Complex.I r c)))) := by
  rw [expand_first v, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  exact wirt_term _ _ _ _ _ rfl rfl
end GlobalTheory.CompanionTheory.LCDer
