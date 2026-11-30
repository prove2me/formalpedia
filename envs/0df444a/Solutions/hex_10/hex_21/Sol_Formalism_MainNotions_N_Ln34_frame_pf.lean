-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.frame_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:18.398642+00:00
-- url     : https://prove2.me/submissions/e1f94026-356e-4683-85b9-9f0e3c429e63

import Definitions.hex_69.hex_38.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfRec
import Definitions.hex_64.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfAB
import Definitions.hex_96.hex_ac.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfBA
import Definitions.hex_65.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfBeta
import Definitions.hex_fb.hex_04.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePf
import Theorems.hex_02.hex_0d.Thm_Formalism_MainNotions_N_Ln34_framepf_back
import Theorems.hex_41.hex_89.Thm_Formalism_MainNotions_N_Ln34_framepf_rec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : FrameStep := by
  intro D HW F Cm CA CB CK hA l _ hl K LL hG π' E hR h' hh' c
  exact framepf_rec D HW F Cm hA.1 l hl K LL hG π' E hR h' hh' c
    fun T hT Bs hπ0 hΔπ hR2 γ0 hu huE hEΔ u huΔ hφ =>
      framepf_back Bs π' c hπ0 hΔπ hR2 γ0 hu hT _ h' _ huE hEΔ u huΔ hφ
end Formalism.MainNotions.N.Ln34
