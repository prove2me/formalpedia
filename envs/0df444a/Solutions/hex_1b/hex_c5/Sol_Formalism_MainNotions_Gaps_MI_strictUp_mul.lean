-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.strictUp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:49.022156+00:00
-- url     : https://prove2.me/submissions/901713cc-6721-42f5-8da8-0034c3b982b4

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution {d : ℕ} {A B : Matrix (Fin k) (Fin k) F} (hA : StrictUp d A)
    (hB : StrictUp 1 B) : StrictUp (d + 1) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l.val < i.val + d
  · rw [hA i l hl, zero_mul]
  · rw [hB l j (by omega), mul_zero]
end Formalism.MainNotions.Gaps.MI
