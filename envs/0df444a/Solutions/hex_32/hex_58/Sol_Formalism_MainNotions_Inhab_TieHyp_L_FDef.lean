-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.TieHyp.L_FDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:37:44.844146+00:00
-- url     : https://prove2.me/submissions/8618265e-21cc-4746-bcf2-3882e47d37ff

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_cc.hex_19.Thm_Formalism_MainNotions_Inhab_tie_FDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.MainNotions.Inhab.TieHyp
variable {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ} (H : TieHyp gatT L0 kapI ep)
  (K : G.Consts) (Cr : ℝ) (Λ : LatIn D)
namespace Formalism.MainNotions.Inhab.TieHyp
theorem _root_.solution : (H.L K Cr Λ).FDef := tie_FDef L0 (instW L0 kapI ep) K _ Λ.len H.hw H.hg H.hu
end Formalism.MainNotions.Inhab.TieHyp
