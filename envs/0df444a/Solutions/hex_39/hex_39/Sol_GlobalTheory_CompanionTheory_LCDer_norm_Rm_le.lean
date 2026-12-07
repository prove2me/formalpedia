-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.norm_Rm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:54.343879+00:00
-- url     : https://prove2.me/submissions/5ca16683-a3d1-4241-a905-32f8bb8072fa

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
theorem _root_.solution (M : complexMatrix3) : ‖Rm M‖ ≤ ‖mulB‖ * ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  calc ‖Rm M X‖ = ‖mulB X M‖ := rfl
    _ ≤ ‖mulB X‖ * ‖M‖ := (mulB X).le_opNorm M
    _ ≤ ‖mulB‖ * ‖X‖ * ‖M‖ := by gcongr; exact mulB.le_opNorm X
    _ = ‖mulB‖ * ‖M‖ * ‖X‖ := by ring
end GlobalTheory.CompanionTheory.LCDer
