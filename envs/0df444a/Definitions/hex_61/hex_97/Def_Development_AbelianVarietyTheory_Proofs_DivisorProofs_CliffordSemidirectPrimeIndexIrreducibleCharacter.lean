-- Prove2me | Definitions.hex_61.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CliffordSemidirectPrimeIndexIrreducibleCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CliffordSemidirectPrimeIndexIrreducibleCharacter
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:58.945516+00:00
-- url     : https://prove2.me/theorems/61970b6e-bfd9-41c6-9e9a-d9f6d2a0f09b
-- title:
--   Clifford Semidirect Prime Index Irreducible Character
-- statement:
--   Definitions and structural lemmas for Clifford Semidirect Prime Index Irreducible Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CliffordSemidirectPrimeIndexIrreducibleCharacter.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_ed.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_StarVirtualCharacterEqApplyInv
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_b1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingEqZeroOfDistinctIrredu
import Definitions.hex_14.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IrreducibleOfVirtualCharacterNormOne
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierSumsCosetsSemidirectCyclic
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


