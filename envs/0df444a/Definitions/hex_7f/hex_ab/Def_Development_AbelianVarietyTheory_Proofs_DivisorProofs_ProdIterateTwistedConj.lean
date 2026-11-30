-- Prove2me | Definitions.hex_7f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIterateTwistedConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIterateTwistedConj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:50:02.203619+00:00
-- url     : https://prove2.me/theorems/7fabf9f7-2d54-5f8d-bfe8-fd320751cdf7
-- title:
--   Prod Iterate Twisted Conj
-- statement:
--   Definitions and structural lemmas for Prod Iterate Twisted Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdIterateTwistedConj.lean

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKRes
open scoped TensorProduct
namespace GlobalTheory.LKResNrmConj
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
end GlobalTheory.LKResNrmConj


