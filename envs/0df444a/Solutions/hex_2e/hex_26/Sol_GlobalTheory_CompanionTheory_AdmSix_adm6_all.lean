-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdmSix.adm6_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:10.394852+00:00
-- url     : https://prove2.me/submissions/b5f1ae82-6459-4491-b0d1-068537b20b0b

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_00.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_74.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FundamentalSequenceContinuityAll
import Theorems.hex_b1.hex_00.Thm_GlobalTheory_FundCont_fundamentalExactSequence_continuity_all_theories


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmSix
namespace GlobalTheory.CompanionTheory.AdmSix
theorem _root_.solution : ∀ D : D7, LocalSituation.adm6 D := GlobalTheory.FundCont.fundamentalExactSequence_continuity_all_theories
end GlobalTheory.CompanionTheory.AdmSix
