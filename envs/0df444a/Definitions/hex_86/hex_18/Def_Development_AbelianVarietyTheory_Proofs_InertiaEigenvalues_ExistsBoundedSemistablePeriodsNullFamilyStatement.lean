-- Prove2me | Definitions.hex_86.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedSemistablePeriodsNullFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedSemistablePeriodsNullFamilyStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:45:20.249824+00:00
-- url     : https://prove2.me/theorems/86183066-869d-5efa-8de5-1cb54d7979dc
-- title:
--   Exists Bounded Semistable Periods Null Family Statement
-- statement:
--   Definitions and structural lemmas for Exists Bounded Semistable Periods Null Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedSemistablePeriodsNullFamilyStatement.lean

import Mathlib
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedSemistablePeriodsNullFamily
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal


