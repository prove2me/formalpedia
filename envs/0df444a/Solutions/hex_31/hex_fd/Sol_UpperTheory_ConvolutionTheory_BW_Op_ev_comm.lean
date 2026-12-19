-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Op.ev_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:37:41.430058+00:00
-- url     : https://prove2.me/submissions/5f4e828b-5834-4acf-863e-7e26b3bb9f05

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField MvPolynomial Filter Topology UpperTheory.ConvolutionTheory PositivityTheory.Rg.Fx
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Op
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (ev : PR K n →+* (H →L[ℂ] H)) (B : H →L[ℂ] H)
namespace UpperTheory.ConvolutionTheory.BW.Op
theorem _root_.solution (a b : PR K n) : Commute (ev a) (ev b) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
end UpperTheory.ConvolutionTheory.BW.Op
