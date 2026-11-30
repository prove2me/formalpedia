-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gamma_sub_solutions_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:19.358132+00:00
-- url     : https://prove2.me/submissions/2d9335df-dd53-4e35-afb7-019f7983d79c

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_48.hex_71.Thm_Formalism_MainNotions_LiftingTheory_coreH_val_holds
import Theorems.hex_27.hex_96.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_ring_and_module_clauses
import Theorems.hex_5c.hex_86.Thm_Formalism_MainNotions_LiftingTheory_coreH_sol_exists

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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h9 : adm9 D HW F) : GammaSubSolutionsExist D HW F := fun l _ K s LL h hA T hT i _ b hb z hz c₀ =>
  coreH_sol_exists _ (fun y => ((D.loc l).v_O LL _).2 y.2)
    (fun x hx => ⟨⟨x, ((D.loc l).v_O LL x).1 hx⟩, rfl⟩) (zl_O_inj LL)
    (uniformizer_ring_and_module_clauses _ (h9 l K s LL h) hA T hT).1 T (uniformizer_ring_and_module_clauses _ (h9 l K s LL h) hA T hT).2
    (coreH_val_holds D HW F l K s LL h hA) i b hb z hz c₀
end Formalism.MainNotions.LiftingTheory
