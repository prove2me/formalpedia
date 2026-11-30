-- Prove2me | Definitions.hex_f7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAddStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAddStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:25:20.727155+00:00
-- url     : https://prove2.me/theorems/f745a247-3bc4-5b3e-8a7e-7a2a4d23af9b
-- title:
--   Smul Add Statement
-- statement:
--   Definitions and structural lemmas for Smul Add Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulAddStatement.lean

import Mathlib
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAdd
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries


