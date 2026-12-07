-- Prove2me | solution 2 for GlobalTheory.T.wachModule_descent_to_tame_subextension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:38:59.431346+00:00
-- url     : https://prove2.me/submissions/d49eab50-3117-4626-b8bc-058bbbf6c3bc

import Mathlib
import Definitions.hex_da.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleDescentToTameSubextension
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleDescentToTameSubextensionStatement
import Theorems.hex_ca.hex_5b.Thm_GlobalTheory_NL_p9_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), P9 D HW F := by
  first | exact @GlobalTheory.NL.p9_statement | exact GlobalTheory.NL.p9_statement | (intros; apply GlobalTheory.NL.p9_statement <;> assumption)
end _root_.GlobalTheory.T
