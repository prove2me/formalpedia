-- Prove2me | Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFormTensorRangeLeUnitaryAutFormsWeightLeveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFormTensorRangeLeUnitaryAutFormsWeightLeveStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:42:47.06133+00:00
-- url     : https://prove2.me/theorems/47aa3114-6fb5-5c8b-9c11-0827dc0ca2e2
-- title:
--   Vector Form Tensor Range Le Unitary Aut Forms Weight Leve Statement
-- statement:
--   Definitions and structural lemmas for Vector Form Tensor Range Le Unitary Aut Forms Weight Leve Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorFormTensorRangeLeUnitaryAutFormsWeightLeveStatement.lean

import Mathlib
import Definitions.hex_76.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFormTensorRangeLeUnitaryAutFormsWeightLeve
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


