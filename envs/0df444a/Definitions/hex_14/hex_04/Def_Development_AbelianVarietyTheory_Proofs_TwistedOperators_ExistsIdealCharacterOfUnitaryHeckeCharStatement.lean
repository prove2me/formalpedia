-- Prove2me | Definitions.hex_14.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdealCharacterOfUnitaryHeckeCharStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdealCharacterOfUnitaryHeckeCharStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:01:49.121515+00:00
-- url     : https://prove2.me/theorems/1404e60b-eab7-5aa6-9fe2-81b59a110d28
-- title:
--   Exists Ideal Character Of Unitary Hecke Char Statement
-- statement:
--   Definitions and structural lemmas for Exists Ideal Character Of Unitary Hecke Char Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdealCharacterOfUnitaryHeckeCharStatement.lean

import Mathlib
import Definitions.hex_db.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdealCharacterOfUnitaryHeckeChar
import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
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


