-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.norm_ell_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:06.632021+00:00
-- url     : https://prove2.me/submissions/8196ec9d-da4c-4e99-b008-dd161ae14d1c

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution (M : complexMatrix3) (i j : Fin 3) : ‖ell M i j‖ ≤ ‖mul3‖ * ‖minv M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun m => ?_
  have h1 : ‖ell M i j m‖ = ‖mul3 (minv M) m i j‖ := rfl
  rw [h1]
  calc ‖mul3 (minv M) m i j‖ ≤ ‖mul3 (minv M) m i‖ := norm_le_pi_norm _ j
    _ ≤ ‖mul3 (minv M) m‖ := norm_le_pi_norm _ i
    _ ≤ ‖mul3 (minv M)‖ * ‖m‖ := (mul3 (minv M)).le_opNorm m
    _ ≤ ‖mul3‖ * ‖minv M‖ * ‖m‖ := by gcongr; exact mul3.le_opNorm _
end GlobalTheory.CompanionTheory.LCDer
