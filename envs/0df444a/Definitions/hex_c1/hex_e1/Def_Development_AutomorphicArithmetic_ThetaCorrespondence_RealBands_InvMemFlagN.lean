-- Prove2me | Definitions.hex_c1.hex_e1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_InvMemFlagN
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_InvMemFlagN
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:22:38.023322+00:00
-- url     : https://prove2.me/theorems/c1e1ae7d-8491-5faf-9e93-511ef527b704
-- title:
--   Inv Mem Flag N
-- statement:
--   Definitions and structural lemmas for Inv Mem Flag N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/InvMemFlagN.lean

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
import Definitions.hex_f9.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Imports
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


