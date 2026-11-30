-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.Dat.sum_segBound_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:46:37.076733+00:00
-- url     : https://prove2.me/submissions/72de4d30-8ac8-42bd-aa2d-478540ec2c77

import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
open Formalism.MainNotions.SelectionLemmas.Pf.Dat
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
namespace Formalism.MainNotions.SelectionLemmas.Pf.Dat
theorem _root_.solution (j : ℤ) (b : ℤ → ℕ) :
    X.segBound p K j b = (X.firstSumFactor * X.sumWf p K j * X.sumTf p K j) * ∏ x ∈ X.F.LLset j, sumBin r K (b x) := by
  unfold segBound firstSumFactor sumWf sumTf sumBin
  ring
end Formalism.MainNotions.SelectionLemmas.Pf.Dat
