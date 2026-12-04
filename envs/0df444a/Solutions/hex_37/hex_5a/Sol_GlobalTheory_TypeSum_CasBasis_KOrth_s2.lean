-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.KOrth.s2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:15:58.934243+00:00
-- url     : https://prove2.me/submissions/4563129f-41b4-4a37-abc7-0005e817b4f6

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_5a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.KOrth
namespace GlobalTheory.TypeSum.CasBasis.KOrth
theorem _root_.solution : invSqrtTwo * invSqrtTwo = 1/2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
end GlobalTheory.TypeSum.CasBasis.KOrth
