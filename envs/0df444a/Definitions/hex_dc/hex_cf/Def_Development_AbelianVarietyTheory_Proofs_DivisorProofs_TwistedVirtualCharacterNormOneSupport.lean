-- Prove2me | Definitions.hex_dc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedVirtualCharacterNormOneSupport
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedVirtualCharacterNormOneSupport
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:46:06.323461+00:00
-- url     : https://prove2.me/theorems/dccf7785-67e2-58e5-99ad-7272ab3bd562
-- title:
--   Twisted Virtual Character Norm One Support
-- statement:
--   Definitions and structural lemmas for Twisted Virtual Character Norm One Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedVirtualCharacterNormOneSupport.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fd.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetPairingNeZeroStatement
import Definitions.hex_85.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumSemidirectCosetCharacterOrthZeroStatement
import Definitions.hex_9f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemidirectCharacterExtOfStableStatement
import Definitions.hex_04.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRestrictedCharacterInIsotypicPartStatement
import Definitions.hex_54.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VirtualCharacterCosetNormOneSingleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
namespace GlobalTheory.Shin
end GlobalTheory.Shin


