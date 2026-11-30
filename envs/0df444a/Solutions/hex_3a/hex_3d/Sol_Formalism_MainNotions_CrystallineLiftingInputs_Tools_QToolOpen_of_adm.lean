-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.QToolOpen_of_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:32.420081+00:00
-- url     : https://prove2.me/submissions/959561ed-a8e1-4360-98a9-03edfdf6297a

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Theorems.hex_00.hex_79.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_extJumps_of
import Theorems.hex_78.hex_66.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_QToolOpen_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.UnusedSlot80
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h1 : Formalism.MainNotions.RamifiedCoefficientChains.adm1 D HW F Cm) (h6 : Formalism.MainNotions.RamifiedCoefficientChains.adm6 D HW F) (h11 : Formalism.MainNotions.RamifiedCoefficientChains.adm11 D)
    (hJ : Formalism.MainNotions.LiftingTheory.adm23 D HW F)
    (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
    [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))] : QToolOpen ((HW l).W K 1 LL hg) :=
  QToolOpen_of _ (h6.1 l K 1 LL hg) (h6.2.2.1 l K 1 LL hg) (h1 l K 1 LL hg).2.2.2.2.2.2.2.2.1
    (h11 l K LL).1 (h11 l K LL).2.1 (h11 l K LL).2.2 (extJumps_of _ (hJ l K LL) (h11 l K LL).2.1)
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
