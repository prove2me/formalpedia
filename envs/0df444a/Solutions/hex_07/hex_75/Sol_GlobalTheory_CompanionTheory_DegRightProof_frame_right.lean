-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegRightProof.frame_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:44:56.029576+00:00
-- url     : https://prove2.me/submissions/3981c482-28e1-4367-8559-a61215ac3c99

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_d8.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeUnderTranslation
import Definitions.hex_ff.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GlobalTheory.CompanionTheory.DegMoveProof
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegRightProof
namespace GlobalTheory.CompanionTheory.DegRightProof
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ} (x h : GA E n)
    (M : Matrix (Fin n) (Fin k) (Ad E)) :
    h.val * (((x * h)⁻¹ : GA E n).val * M) = (x⁻¹ : GA E n).val * M := by
  rw [← Matrix.mul_assoc, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left]
end GlobalTheory.CompanionTheory.DegRightProof
