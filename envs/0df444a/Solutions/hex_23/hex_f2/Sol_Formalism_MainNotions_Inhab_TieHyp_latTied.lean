-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.TieHyp.latTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:43.923022+00:00
-- url     : https://prove2.me/submissions/8a2a0f01-602d-4163-8c6a-ff0354f86b16

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_93.hex_54.Thm_Formalism_MainNotions_Inhab_LatHyp_latTied
import Theorems.hex_a4.hex_de.Thm_Formalism_MainNotions_Inhab_instW_fill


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
theorem _root_.solution : G.LatTied gatT (H.Gx K Cr Λ) (H.Gy K Cr Λ) := (H.latHyp K Cr Λ).latTied (instW_fill L0 kapI ep)
end Formalism.MainNotions.Inhab.TieHyp
