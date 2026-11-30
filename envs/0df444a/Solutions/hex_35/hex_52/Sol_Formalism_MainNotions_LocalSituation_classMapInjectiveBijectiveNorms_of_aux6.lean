-- Prove2me | solution 1 for Formalism.MainNotions.LocalSituation.classMapInjectiveBijectiveNorms_of_aux6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:38:51.838116+00:00
-- url     : https://prove2.me/submissions/d0ff6772-ad14-4409-a18e-0582cd4aa772

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalSituation
open Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LocalSituation
theorem _root_.solution {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    (h : Conclusion6 D HW F) : ClassMapInjectiveBijectiveNorms D HW F :=
  fun l _ K s LL g => ⟨(h l K s LL g).1, (h l K s LL g).2.1, (h l K s LL g).2.2.1⟩
end Formalism.MainNotions.LocalSituation
