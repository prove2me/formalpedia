-- Prove2me | Definitions.hex_2a.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvCoef
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvCoef
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:47:35.078856+00:00
-- url     : https://prove2.me/theorems/2a4d8f4f-a918-5e51-ad23-cb51ad5cd7c5
-- title:
--   Conv Coef
-- statement:
--   Definitions and structural lemmas for Conv Coef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/ConvCoef.lean

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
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


