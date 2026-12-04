-- Prove2me | Definitions.hex_e4.hex_34.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ContinuousAverage
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ContinuousAverage
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:45:14.576413+00:00
-- url     : https://prove2.me/theorems/e434c089-7df1-5dfd-b049-507fd34218fc
-- title:
--   Continuous Average
-- statement:
--   Definitions and structural lemmas for Continuous Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/ContinuousAverage.lean

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
import Definitions.hex_ac.hex_e7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Weight
import Definitions.hex_c5.hex_f5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsCompactBall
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


