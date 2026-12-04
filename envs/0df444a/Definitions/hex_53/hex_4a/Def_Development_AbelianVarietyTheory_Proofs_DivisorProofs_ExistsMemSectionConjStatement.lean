-- Prove2me | Definitions.hex_53.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSectionConjStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSectionConjStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:37:23.443164+00:00
-- url     : https://prove2.me/theorems/534af88c-7f45-58f7-9287-8612b40c0955
-- title:
--   Exists Mem Section Conj Statement
-- statement:
--   Definitions and structural lemmas for Exists Mem Section Conj Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemSectionConjStatement.lean

import Mathlib
import Definitions.hex_84.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSectionConj
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


