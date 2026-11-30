-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.wach_characterisation_of_tenth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:38:06.504152+00:00
-- url     : https://prove2.me/submissions/700f8c62-9e59-429f-bd67-753c8b3b1c4f

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Theorems.hex_86.hex_00.Thm_Formalism_MainNotions_DeltaInvariantLattices_product_first_zeroth_parts_iff_wach_and_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    (h : product_first_zeroth_parts D HW F) : WachCharacterisation D HW F := ((product_first_zeroth_parts_iff_wach_and_twist D HW F).1 h).1
end Formalism.MainNotions.DeltaInvariantLattices
