-- Prove2me | Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticPolyConjSelfReciprocalCoeffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticPolyConjSelfReciprocalCoeffStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:08:00.079957+00:00
-- url     : https://prove2.me/theorems/c2927675-f723-5bce-9296-d286bd5c1c13
-- title:
--   Elliptic Poly Conj Self Reciprocal Coeff Statement
-- statement:
--   Definitions and structural lemmas for Elliptic Poly Conj Self Reciprocal Coeff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticPolyConjSelfReciprocalCoeffStatement.lean

import Mathlib
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticPolyConjSelfReciprocalCoeff
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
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


