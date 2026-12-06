-- Prove2me | Definitions.hex_6e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffsValuedBoundedOnCompactGLStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffsValuedBoundedOnCompactGLStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T19:00:46.475071+00:00
-- url     : https://prove2.me/theorems/6e19c207-b312-5848-90e2-b8d83cc445d1
-- title:
--   Charpoly Coeffs Valued Bounded On Compact GLStatement
-- statement:
--   Definitions and structural lemmas for Charpoly Coeffs Valued Bounded On Compact GLStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyCoeffsValuedBoundedOnCompactGLStatement.lean

import Mathlib
import Definitions.hex_63.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffsValuedBoundedOnCompactGL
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


