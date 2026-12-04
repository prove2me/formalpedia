-- Prove2me | Definitions.hex_05.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetRestrictedProductEqProdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetRestrictedProductEqProdStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:50:25.400768+00:00
-- url     : https://prove2.me/theorems/05bf4cc2-c0f1-501d-a5b4-125d163951a6
-- title:
--   Finsum Double Coset Restricted Product Eq Prod Statement
-- statement:
--   Definitions and structural lemmas for Finsum Double Coset Restricted Product Eq Prod Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumDoubleCosetRestrictedProductEqProdStatement.lean

import Mathlib
import Definitions.hex_79.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetRestrictedProductEqProd
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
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


