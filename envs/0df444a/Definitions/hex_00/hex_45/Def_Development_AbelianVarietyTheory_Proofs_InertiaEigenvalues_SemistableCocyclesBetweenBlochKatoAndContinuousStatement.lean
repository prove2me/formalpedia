-- Prove2me | Definitions.hex_00.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableCocyclesBetweenBlochKatoAndContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableCocyclesBetweenBlochKatoAndContinuousStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:30.272652+00:00
-- url     : https://prove2.me/theorems/0045721e-6148-5a00-8eae-e0e50c837927
-- title:
--   Semistable Cocycles Between Bloch Kato And Continuous Statement
-- statement:
--   Definitions and structural lemmas for Semistable Cocycles Between Bloch Kato And Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableCocyclesBetweenBlochKatoAndContinuousStatement.lean

import Mathlib
import Definitions.hex_80.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableCocyclesBetweenBlochKatoAndContinuous
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per


