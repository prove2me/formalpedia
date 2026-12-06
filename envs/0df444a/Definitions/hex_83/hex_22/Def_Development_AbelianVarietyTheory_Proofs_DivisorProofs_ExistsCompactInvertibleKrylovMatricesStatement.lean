-- Prove2me | Definitions.hex_83.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactInvertibleKrylovMatricesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactInvertibleKrylovMatricesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T18:49:03.446494+00:00
-- url     : https://prove2.me/theorems/83220b99-f4e1-5dcb-a6e7-a3e9fe7bc40c
-- title:
--   Exists Compact Invertible Krylov Matrices Statement
-- statement:
--   Definitions and structural lemmas for Exists Compact Invertible Krylov Matrices Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactInvertibleKrylovMatricesStatement.lean

import Mathlib
import Definitions.hex_43.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactInvertibleKrylovMatrices
import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_61.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrylovApply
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


