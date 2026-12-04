-- Prove2me | Definitions.hex_c6.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IntegralCoefEqZero
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IntegralCoefEqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T06:50:24.762313+00:00
-- url     : https://prove2.me/theorems/c67fa21a-50b8-5421-82d2-d1fb49827ae0
-- title:
--   Integral Coef Eq Zero
-- statement:
--   Definitions and structural lemmas for Integral Coef Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/IntegralCoefEqZero.lean

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
import Definitions.hex_b9.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Abstract
import Definitions.hex_2a.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvCoef
import Definitions.hex_e4.hex_34.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ContinuousAverage
import Definitions.hex_c1.hex_e1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_InvMemFlagN
import Definitions.hex_83.hex_f9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FlagNW
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd UpperTheory.Lit.Cusp
open GlobalTheory.Dec (IsHaarSub IsIsoC NW IsSqIntIrr)
open scoped Topology InnerProductSpace


