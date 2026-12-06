-- Prove2me | Definitions.hex_c3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusLeviMaximalCompactOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusLeviMaximalCompactOneStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:59:48.643924+00:00
-- url     : https://prove2.me/theorems/c339459a-462c-5306-b0a9-b3b5c0b87468
-- title:
--   Modulus Levi Maximal Compact One Statement
-- statement:
--   Definitions and structural lemmas for Modulus Levi Maximal Compact One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusLeviMaximalCompactOneStatement.lean

import Mathlib
import Definitions.hex_51.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusLeviMaximalCompactOne
import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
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


