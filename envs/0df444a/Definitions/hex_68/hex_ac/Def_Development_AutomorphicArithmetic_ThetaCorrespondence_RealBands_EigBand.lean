-- Prove2me | Definitions.hex_68.hex_ac.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_EigBand
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_EigBand
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:00:49.857404+00:00
-- url     : https://prove2.me/theorems/68ac0e9d-21a8-5c5e-ab3e-14063dd72359
-- title:
--   Eig Band
-- statement:
--   Definitions and structural lemmas for Eig Band, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/EigBand.lean

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter UpperTheory.Lit.Cusp
open scoped Topology


