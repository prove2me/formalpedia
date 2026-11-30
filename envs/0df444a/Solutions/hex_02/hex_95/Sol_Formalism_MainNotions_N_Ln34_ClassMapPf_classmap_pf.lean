-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ClassMapPf.classmap_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:49:33.048797+00:00
-- url     : https://prove2.me/submissions/741c6fc0-daf6-45af-8556-b66cb0d47191

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
import Theorems.hex_d9.hex_1e.Thm_Formalism_MainNotions_N_Ln34_ClassMapPf_classmap_of_frobpin
import Theorems.hex_e0.hex_66.Thm_Formalism_MainNotions_N_Ln34_frobPiNCondition
import Theorems.hex_57.hex_f9.Thm_Formalism_MainNotions_N_Ln34_frobpin_sK_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ClassMapPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34.ClassMapPf
theorem _root_.solution : Formalism.MainNotions.N.Ln34.ClassMapStep :=
  classmap_of_frobpin (fun _l _ hl K LL hG => Formalism.MainNotions.N.Ln34.frobpin_sK_pos hl K LL hG)
    Formalism.MainNotions.N.Ln34.frobPiNCondition
end Formalism.MainNotions.N.Ln34.ClassMapPf
