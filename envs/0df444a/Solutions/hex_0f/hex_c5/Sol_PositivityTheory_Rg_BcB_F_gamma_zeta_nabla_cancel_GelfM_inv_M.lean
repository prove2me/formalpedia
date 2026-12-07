-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM.inv_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:35:54.757718+00:00
-- url     : https://prove2.me/submissions/984ee24d-85fb-4f23-89a0-5881fa2c4193

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Definitions.hex_05.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq
import Theorems.hex_e8.hex_eb.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfM_M_mul_S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
open PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
open PowerSeries
variable {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
theorem _root_.solution (A : Matrix (Fin n) (Fin n) ℂ) : (M A)⁻¹ = S A := Matrix.inv_eq_right_inv (M_mul_S A)
end PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
