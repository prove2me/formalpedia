-- Prove2me | Definitions.hex_1e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceWeightFormsEqDimMulRationalClassesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceWeightFormsEqDimMulRationalClassesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T17:45:21.352723+00:00
-- url     : https://prove2.me/theorems/1e2f8794-c177-5523-932c-72d04ae65327
-- title:
--   Hecke Trace Weight Forms Eq Dim Mul Rational Classes Statement
-- statement:
--   Definitions and structural lemmas for Hecke Trace Weight Forms Eq Dim Mul Rational Classes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTraceWeightFormsEqDimMulRationalClassesStatement.lean

import Mathlib
import Definitions.hex_de.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceWeightFormsEqDimMulRationalClasses
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


