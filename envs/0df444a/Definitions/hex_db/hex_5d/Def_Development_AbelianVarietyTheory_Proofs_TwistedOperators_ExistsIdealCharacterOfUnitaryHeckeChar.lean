-- Prove2me | Definitions.hex_db.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdealCharacterOfUnitaryHeckeChar
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdealCharacterOfUnitaryHeckeChar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:54:42.516184+00:00
-- url     : https://prove2.me/theorems/db5d02d2-f9fe-4eeb-81ee-b758e0452cd8
-- title:
--   Exists Ideal Character Of Unitary Hecke Char
-- statement:
--   Definitions and structural lemmas for Exists Ideal Character Of Unitary Hecke Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdealCharacterOfUnitaryHeckeChar.lean

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_12.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RayCharacterExtendsToIdeals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Classical
open scoped ContDiff
open Formalism.L2.Host (HChar)
namespace GlobalTheory
end GlobalTheory


