-- Prove2me | Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteIndexLeviSubgroupUnipotentConjIntegrStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteIndexLeviSubgroupUnipotentConjIntegrStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:00:51.739483+00:00
-- url     : https://prove2.me/theorems/3339f8ae-afe2-589f-9618-2b001e670573
-- title:
--   Exists Finite Index Levi Subgroup Unipotent Conj Integr Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Index Levi Subgroup Unipotent Conj Integr Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteIndexLeviSubgroupUnipotentConjIntegrStatement.lean

import Mathlib
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteIndexLeviSubgroupUnipotentConjIntegr
import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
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


