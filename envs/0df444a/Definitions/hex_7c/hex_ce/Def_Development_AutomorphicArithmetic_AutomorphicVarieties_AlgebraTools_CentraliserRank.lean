-- Prove2me | Definitions.hex_7c.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CentraliserRank
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CentraliserRank
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:10:20.375537+00:00
-- url     : https://prove2.me/theorems/7cce551b-9587-41cf-bd64-28bb1a93a93e
-- title:
--   Centraliser Rank
-- statement:
--   Definitions and structural lemmas for Centraliser Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CentraliserRank.lean

import Definitions.hex_29.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagCoi
import Definitions.hex_97.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagNeZero
import Definitions.hex_08.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CoiConjSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct


