-- Prove2me | solution 1 for GlobalTheory.Chamber.NonProp.pr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:58:23.134068+00:00
-- url     : https://prove2.me/submissions/36f48aed-4e98-4918-972a-29107c86d907

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.NonProp
variable {k : ℕ}
namespace GlobalTheory.Chamber.NonProp
theorem _root_.solution (T : Finset (SV k)) (x : A0 k) : pr T x ∈ aP T := Submodule.starProjection_apply_mem _ _
end GlobalTheory.Chamber.NonProp
