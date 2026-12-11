-- Prove2me | Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceHeckeLevelVectorsEqDimMulLocalTracesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceHeckeLevelVectorsEqDimMulLocalTracesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T06:16:18.464238+00:00
-- url     : https://prove2.me/theorems/8cf736d3-b10a-5bee-8050-31557851884e
-- title:
--   Trace Hecke Level Vectors Eq Dim Mul Local Traces Statement
-- statement:
--   Definitions and structural lemmas for Trace Hecke Level Vectors Eq Dim Mul Local Traces Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceHeckeLevelVectorsEqDimMulLocalTracesStatement.lean

import Mathlib
import Definitions.hex_6d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceHeckeLevelVectorsEqDimMulLocalTraces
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


