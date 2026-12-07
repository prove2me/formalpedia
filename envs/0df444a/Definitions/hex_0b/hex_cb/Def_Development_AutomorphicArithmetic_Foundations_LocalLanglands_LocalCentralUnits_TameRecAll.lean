-- Prove2me | Definitions.hex_0b.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TameRecAll
-- name    : Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TameRecAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:30.27695+00:00
-- url     : https://prove2.me/theorems/0bcb2a00-43c4-572e-9ee9-0a166eb26069
-- title:
--   Tame Rec All
-- statement:
--   Definitions and structural lemmas for Tame Rec All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/TameRecAll.lean

import Definitions.hex_71.hex_f3.Def_Development_AutomorphicArithmetic_WhittakerHecke_LocalArtinInertiaValuationOfUniformizerPrime
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


