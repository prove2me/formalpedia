-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.TieHyp.defs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:37:46.331314+00:00
-- url     : https://prove2.me/submissions/cc81cf38-a6cf-46a2-b6cb-ab36b5b3b7be

import Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_ae.hex_78.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmKap
import Theorems.hex_fe.hex_6d.Thm_Formalism_MainNotions_Inhab_defs_of_shared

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
namespace Formalism.MainNotions.Inhab
namespace TieHyp
theorem _root_.solution {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {C : FC} {R : Ranks} {sc : Scale} {Sc : ℝ}
    (H : TieHyp gatT L0 (kapIOf R sc Sc C.GK) (epOf C.cX.Ce R sc)) (hR : D.R = R) (hsc : L0.sc = sc)
    (hSc : L0.Sc = Sc) (Λ : LatIn D) : EpDef (H.Gx C.GK C.Cr Λ) C.cX.Ce ∧ KapIDef (H.Gx C.GK C.Cr Λ) C.GK :=
  defs_of_shared (H.Gx C.GK C.Cr Λ) C.GK C.cX.Ce hR hsc hSc rfl rfl
end TieHyp
end Formalism.MainNotions.Inhab
