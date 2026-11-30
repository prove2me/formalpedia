-- Prove2me | solution 1 for GlobalTheory.NormSum.Pair.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:39:40.819989+00:00
-- url     : https://prove2.me/submissions/71ff31dc-0d01-425b-8089-11bf8373da48

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}
namespace GlobalTheory.NormSum
namespace Pair
theorem _root_.solution (P : Pair D cc δ t0 Q) (h : GA D P.d) : 0 ≤ P.sq h :=
  Finset.sum_nonneg fun _ _ => by positivity
end Pair
end GlobalTheory.NormSum
