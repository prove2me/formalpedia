-- Prove2me | Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveInducedModuleShiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveInducedModuleShiftStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T03:41:35.870023+00:00
-- url     : https://prove2.me/theorems/2497c7b2-ba34-5555-addc-cd106c52d742
-- title:
--   Positive Induced Module Shift Statement
-- statement:
--   Definitions and structural lemmas for Positive Induced Module Shift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PositiveInducedModuleShiftStatement.lean

import Mathlib
import Definitions.hex_fc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveInducedModuleShift
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)


