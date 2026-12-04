-- Prove2me | Definitions.hex_83.hex_f9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FlagNW
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FlagNW
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:27:19.446484+00:00
-- url     : https://prove2.me/theorems/83f94bf5-f53c-54ec-9d4e-9de3f5b7e88d
-- title:
--   Flag NW
-- statement:
--   Definitions and structural lemmas for Flag NW, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/FlagNW.lean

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


