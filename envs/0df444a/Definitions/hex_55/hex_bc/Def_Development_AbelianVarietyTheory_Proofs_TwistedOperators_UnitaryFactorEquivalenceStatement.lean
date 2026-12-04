-- Prove2me | Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalenceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:12:19.10402+00:00
-- url     : https://prove2.me/theorems/55bcb313-8433-5445-9d40-23465a804236
-- title:
--   Unitary Factor Equivalence Statement
-- statement:
--   Definitions and structural lemmas for Unitary Factor Equivalence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFactorEquivalenceStatement.lean

import Mathlib
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalence
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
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


