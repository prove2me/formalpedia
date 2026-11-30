-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.ann_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:56:47.116688+00:00
-- url     : https://prove2.me/submissions/31eef577-4873-425d-96ea-88ee32607dcf

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_1a.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace GMod
theorem _root_.solution (F : GMod B R k) (s : R) (d d' : Deg k) :
    (F.shift d).ann s d' = (F.ann s d').shift d := by
  have h : ∀ m : Deg k, m - d' - d = m - d - d' := fun m => sub_right_comm m d' d
  unfold GMod.ann GMod.shift GMod.sub
  simp only [h]
end GMod
end Formalism.MainNotions.V.Pf.V2.Calc
