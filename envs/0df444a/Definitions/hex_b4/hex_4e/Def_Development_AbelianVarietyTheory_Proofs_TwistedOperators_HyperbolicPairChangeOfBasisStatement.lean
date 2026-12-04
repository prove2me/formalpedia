-- Prove2me | Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairChangeOfBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairChangeOfBasisStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:50:51.331941+00:00
-- url     : https://prove2.me/theorems/b44ebc77-ce0d-5518-917a-246c46901028
-- title:
--   Hyperbolic Pair Change Of Basis Statement
-- statement:
--   Definitions and structural lemmas for Hyperbolic Pair Change Of Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairChangeOfBasisStatement.lean

import Mathlib
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairChangeOfBasis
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


