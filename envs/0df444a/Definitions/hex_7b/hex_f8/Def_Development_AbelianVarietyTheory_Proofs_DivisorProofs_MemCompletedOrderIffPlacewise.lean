-- Prove2me | Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:12:49.748211+00:00
-- url     : https://prove2.me/theorems/7bf8a4b6-c344-5d21-a91a-66ff0e0fd676
-- title:
--   Mem Completed Order Iff Placewise
-- statement:
--   Definitions and structural lemmas for Mem Completed Order Iff Placewise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompletedOrderIffPlacewise.lean

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ab.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
namespace GlobalTheory.CMVal.HatPlace
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.CMVal.HatPlace


