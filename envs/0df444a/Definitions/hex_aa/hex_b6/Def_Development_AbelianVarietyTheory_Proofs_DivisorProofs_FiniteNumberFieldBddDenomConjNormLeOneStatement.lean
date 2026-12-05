-- Prove2me | Definitions.hex_aa.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNumberFieldBddDenomConjNormLeOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNumberFieldBddDenomConjNormLeOneStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T23:19:31.874316+00:00
-- url     : https://prove2.me/theorems/aab6ef2f-4f89-561d-8bd1-89b58b66bf44
-- title:
--   Finite Number Field Bdd Denom Conj Norm Le One Statement
-- statement:
--   Definitions and structural lemmas for Finite Number Field Bdd Denom Conj Norm Le One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNumberFieldBddDenomConjNormLeOneStatement.lean

import Mathlib
import Definitions.hex_65.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNumberFieldBddDenomConjNormLeOne
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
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


