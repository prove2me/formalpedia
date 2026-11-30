-- Prove2me | Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetIsTA
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetIsTA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:41:28.492261+00:00
-- url     : https://prove2.me/theorems/8a2f5031-6019-435d-9bda-34591cd74a62
-- title:
--   Unitary Det Is TA
-- statement:
--   Definitions and structural lemmas for Unitary Det Is TA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDetIsTA.lean

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls
noncomputable section
namespace GlobalTheory
open IsDedekindDomain
open scoped TensorProduct
end GlobalTheory


