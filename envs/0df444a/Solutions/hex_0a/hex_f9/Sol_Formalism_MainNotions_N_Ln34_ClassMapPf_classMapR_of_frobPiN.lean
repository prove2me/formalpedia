-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ClassMapPf.classMapR_of_frobPiN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:10:41.713132+00:00
-- url     : https://prove2.me/submissions/6da6072c-d5a2-421f-9f04-34527cc96817

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
import Theorems.hex_9c.hex_dc.Thm_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_of
import Theorems.hex_3a.hex_54.Thm_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_MK_pos
import Theorems.hex_03.hex_b4.Thm_Formalism_MainNotions_CrystallineLiftingBounds_resK_holds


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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h1 : adm1 D HW F Cm) (h2 : adm2 D HW F)
    (hsK : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ K LL : FinExt l, Good K 1 LL → 1 ≤ sK l K)
    (hF : frobPiNR D HW) : classMapR D HW := by
  intro l _ hl K LL hG π' E hp9 T h' hh' hc hj c
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hsK := hsK l hl K LL hG
  exact classMapPf_of _ T π' E (eK K) (sK l K) h' (MK l K h') c ((HW l).W_s K 1 LL hG)
    (by rw [hp]; exact hl) hsK (classMapPf_MK_pos K h' hh' hsK) hp9
    (hF l hl K LL hG π' E hp9 T h' hh' hc hj)
    ((h2 l K 1 LL hG).1 T hc).2 ((h2 l K 1 LL hG).2.1 T hc) ((h1 l K 1 LL hG).2.2.2.2.2.2.1 T hc)
    (Formalism.MainNotions.CrystallineLiftingBounds.resK_holds D HW F l K 1 LL hG)
end Formalism.MainNotions.N.Ln34.ClassMapPf
