-- Prove2me | Definitions.hex_81.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIsomorphismLocalCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIsomorphismLocalCompatibleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:23:06.835631+00:00
-- url     : https://prove2.me/theorems/81dc624d-75a4-50db-b9cf-32720fa609f5
-- title:
--   Place Isomorphism Local Compatible Statement
-- statement:
--   Definitions and structural lemmas for Place Isomorphism Local Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaceIsomorphismLocalCompatibleStatement.lean

import Mathlib
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIsomorphismLocalCompatible
import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_04.hex_33.Def_CompanionTheory_EightfoldTheory_ZeroLevelTheory_LocalLanglands_Imports
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


