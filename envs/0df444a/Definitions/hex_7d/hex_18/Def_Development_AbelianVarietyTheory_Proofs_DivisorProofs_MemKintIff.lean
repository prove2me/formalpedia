-- Prove2me | Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:30:29.773944+00:00
-- url     : https://prove2.me/theorems/7d188526-2060-5f73-8ac3-59d1e4bed585
-- title:
--   Mem Kint Iff
-- statement:
--   Definitions and structural lemmas for Mem Kint Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKintIff.lean

import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
namespace GlobalTheory.LKLoc
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
end GlobalTheory.LKLoc


