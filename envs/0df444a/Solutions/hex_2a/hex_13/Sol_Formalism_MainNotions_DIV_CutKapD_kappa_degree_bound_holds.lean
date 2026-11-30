-- Prove2me | solution 1 for Formalism.MainNotions.DIV.CutKapD.kappa_degree_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:42.615158+00:00
-- url     : https://prove2.me/submissions/00f7cfbc-53f3-49bf-ab7b-8bd133324f53

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_KapDLemmaBridge
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Theorems.hex_1b.hex_27.Thm_Formalism_MainNotions_DIV_CutKapD_dprop_true
import Theorems.hex_1d.hex_39.Thm_ConditionalKappaBounds_KapD_kappa_bound_of_prop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutKapD
open Finset ConditionalKappaBounds.KapD
namespace Formalism.MainNotions.DIV.CutKapD
theorem _root_.solution : ∃ C : ℝ, ∀ (D : Formalism.BasicNotions.D7) (L : Formalism.BasicNotions.SizeData₂ D), Formalism.MainNotions.LiftErrorLocal.ThetaAdjointPositiveScalar D L C :=
  ConditionalKappaBounds.KapD.kappa_bound_of_prop dprop_true
end Formalism.MainNotions.DIV.CutKapD
