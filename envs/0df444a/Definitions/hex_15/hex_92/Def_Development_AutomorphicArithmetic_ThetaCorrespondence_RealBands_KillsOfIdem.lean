-- Prove2me | Definitions.hex_15.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_KillsOfIdem
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_KillsOfIdem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:25:36.700207+00:00
-- url     : https://prove2.me/theorems/15923bb2-d5eb-4bc3-8edb-12f865f4a0df
-- title:
--   Kills Of Idem
-- statement:
--   Definitions and structural lemmas for Kills Of Idem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/KillsOfIdem.lean

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_ee.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvEig
import Definitions.hex_e3.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvAssoc
import Definitions.hex_e4.hex_2f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ExistsCompactTail
import Definitions.hex_64.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_OpLeHalf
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


