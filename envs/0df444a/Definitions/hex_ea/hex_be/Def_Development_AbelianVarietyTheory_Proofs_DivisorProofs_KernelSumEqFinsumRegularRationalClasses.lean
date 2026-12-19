-- Prove2me | Definitions.hex_ea.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelSumEqFinsumRegularRationalClasses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelSumEqFinsumRegularRationalClasses
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T13:34:09.242385+00:00
-- url     : https://prove2.me/theorems/eabe093e-96bb-588c-a5bf-1973abf01187
-- title:
--   Kernel Sum Eq Finsum Regular Rational Classes
-- statement:
--   Definitions and structural lemmas for Kernel Sum Eq Finsum Regular Rational Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelSumEqFinsumRegularRationalClasses.lean

import Mathlib
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_aa.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumEqFinsumConjugacyClassesCentraliserCosetsStatement
import Definitions.hex_c8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldDoubleCosetClassSumToSubgroupStatement
import Definitions.hex_e1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRangeStatement
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetRationalProductOfLocalLevelsStatement
import Definitions.hex_72.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefiniteUnitaryRationalInfConjLevelStatement
import Definitions.hex_2d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRationalPointsSupportDefiniteUnitaryTestFuStatement
import Definitions.hex_f1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCharpolyOfTestFunctionNeZeroRegularPlacStatement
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
namespace GlobalTheory.BCT.Regroup
end GlobalTheory.BCT.Regroup
namespace GlobalTheory.BCT.Regroup
end GlobalTheory.BCT.Regroup
namespace GlobalTheory.BCT.Regroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.BCT.Regroup


