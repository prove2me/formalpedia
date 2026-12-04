-- Prove2me | Definitions.hex_cc.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceExponentFunctionalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceExponentFunctionalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:59:12.748143+00:00
-- url     : https://prove2.me/theorems/cc673ba3-6e65-5d8e-be2e-688f3c8ac57d
-- title:
--   KStable Subspace Exponent Functional Statement
-- statement:
--   Definitions and structural lemmas for KStable Subspace Exponent Functional Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KStableSubspaceExponentFunctionalStatement.lean

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceExponentFunctional
import Mathlib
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


