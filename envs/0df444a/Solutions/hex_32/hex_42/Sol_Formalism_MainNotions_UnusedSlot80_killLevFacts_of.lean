-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.killLevFacts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:23.955428+00:00
-- url     : https://prove2.me/submissions/433b64de-1053-4277-9bb6-eefa30c4606c

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_cb.hex_56.Thm_Formalism_MainNotions_UnusedSlot80_LG_levGrad_of
import Theorems.hex_2a.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_levg_chi
import Theorems.hex_a8.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_levg_charZero
import Theorems.hex_70.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_ring_condition_uniformizer_polynomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) : KillLevFacts D HW := by
  intro l _ K LL hG hA _
  have hR := ring_condition_uniformizer_polynomial D HW F h9 l K LL hA
  obtain ⟨z, hz, hz1⟩ := levg_chi (D.loc l) (HW l) K LL hG
  haveI := levg_charZero LL
  exact Formalism.MainNotions.UnusedSlot80.LG.levGrad_of _ hR z hz hz1
end Formalism.MainNotions.UnusedSlot80
