-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.hstr_ps_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:10:25.214363+00:00
-- url     : https://prove2.me/submissions/7d07fcf0-70c7-4f66-963e-677e2c370a43

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_0a.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_hstr_ps_complete
import Theorems.hex_b4.hex_04.Thm_Formalism_MainNotions_LiftingTheory_phib_OL_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) :
    IsAdicComplete (hstrI₀ ↥(OL LL) ((D.loc l).PD K).p) (PowerSeries ↥(OL LL)) := by
  rw [(D.loc l).PD_p K]
  have := phib_OL_complete LL
  exact hstr_ps_complete ((l : ℕ) : ↥(OL LL))
end Formalism.MainNotions.LiftingTheory
