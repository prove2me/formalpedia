-- Prove2me | Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:17:47.600284+00:00
-- url     : https://prove2.me/theorems/41622052-4152-434e-8826-a9b2d217e84e
-- title:
--   Gamma Action Reduction Statement
-- statement:
--   Definitions and structural lemmas for Gamma Action Reduction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionReductionStatement.lean

import Mathlib
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries


