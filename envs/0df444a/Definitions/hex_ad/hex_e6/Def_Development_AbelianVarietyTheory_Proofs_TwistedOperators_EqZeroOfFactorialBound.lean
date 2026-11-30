-- Prove2me | Definitions.hex_ad.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBound
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:08:34.159597+00:00
-- url     : https://prove2.me/theorems/ade65805-cbdd-4849-9f73-0a0bd8ce2442
-- title:
--   Eq Zero Of Factorial Bound
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Factorial Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFactorialBound.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
namespace GlobalTheory.FactorialJet
open Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
end GlobalTheory.FactorialJet


