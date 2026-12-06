-- Prove2me | Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOrEqOfUnderMaximalRealSubfieldEqCMFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOrEqOfUnderMaximalRealSubfieldEqCMFieldStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:55:24.192903+00:00
-- url     : https://prove2.me/theorems/5a6f767f-b9ff-5cc9-8a1e-03cf8785a4d3
-- title:
--   Eq Or Eq Of Under Maximal Real Subfield Eq CMField Statement
-- statement:
--   Definitions and structural lemmas for Eq Or Eq Of Under Maximal Real Subfield Eq CMField Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOrEqOfUnderMaximalRealSubfieldEqCMFieldStatement.lean

import Mathlib
import Definitions.hex_8d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOrEqOfUnderMaximalRealSubfieldEqCMField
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


