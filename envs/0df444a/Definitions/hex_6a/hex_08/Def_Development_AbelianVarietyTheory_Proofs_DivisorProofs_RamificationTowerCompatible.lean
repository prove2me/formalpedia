-- Prove2me | Definitions.hex_6a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationTowerCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationTowerCompatible
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:54.978701+00:00
-- url     : https://prove2.me/theorems/6a088b38-6e10-5ea9-8e39-2741aa874470
-- title:
--   Ramification Tower Compatible
-- statement:
--   Definitions and structural lemmas for Ramification Tower Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationTowerCompatible.lean

import Mathlib
import Definitions.hex_9a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothCharCompNormU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BCChar
open scoped GroundTheory.Global.AdicLiesOver
end GlobalTheory.BCChar
end


