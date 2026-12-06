-- Prove2me | Definitions.hex_99.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUnipotentInCompactSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUnipotentInCompactSubgroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:57:25.580011+00:00
-- url     : https://prove2.me/theorems/99b63e2a-4ef4-5ee9-8574-b3f1bf392fc9
-- title:
--   Compact Unipotent In Compact Subgroup
-- statement:
--   Definitions and structural lemmas for Compact Unipotent In Compact Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactUnipotentInCompactSubgroup.lean

import Mathlib
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply
import Definitions.hex_76.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactSubgroup
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.WhitHered Matrix GlobalTheory.InertSupp
namespace GlobalTheory.UnipCptSub
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
end GlobalTheory.UnipCptSub


