-- Prove2me | Definitions.hex_3f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumEqMassMulOrbitalIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumEqMassMulOrbitalIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:44:38.469458+00:00
-- url     : https://prove2.me/theorems/3fe0deb1-f860-508f-a41a-eaa3a55ea230
-- title:
--   Class Sum Eq Mass Mul Orbital Integral
-- statement:
--   Definitions and structural lemmas for Class Sum Eq Mass Mul Orbital Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumEqMassMulOrbitalIntegral.lean

import Mathlib
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_75.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevel
import Definitions.hex_41.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetRegroupCommutativeStatement
import Definitions.hex_81.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeveStatement
import Definitions.hex_d1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeProductOfLocalTestFunctionsSectionStatement
import Definitions.hex_66.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerRegularRationalPointFiniteAdelicCommStatement
import Definitions.hex_41.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStabiliserLeCentraliserCompactPartStatement
import Definitions.hex_41.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularRationalPointTestSupportDoubleCosetsFinitStatement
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
namespace GlobalTheory.BCT.ClsOrb
end GlobalTheory.BCT.ClsOrb


