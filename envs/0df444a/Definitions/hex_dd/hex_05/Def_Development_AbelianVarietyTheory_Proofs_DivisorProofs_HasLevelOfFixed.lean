-- Prove2me | Definitions.hex_dd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLevelOfFixed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLevelOfFixed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T17:57:31.412558+00:00
-- url     : https://prove2.me/theorems/dd05062f-7653-5700-8abd-801a81faa5a2
-- title:
--   Has Level Of Fixed
-- statement:
--   Definitions and structural lemmas for Has Level Of Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasLevelOfFixed.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductEqFinprodStatement
import Definitions.hex_4f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnitStatement
import Definitions.hex_fa.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAutFormsWeightLevelFiniteSumFixedVectorsStatement
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceHeckeLevelVectorsEqDimMulLocalTracesStatement
import Definitions.hex_1e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceWeightFormsEqDimMulRationalClassesStatement
import Definitions.hex_0d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOnInvariantSubmoduleISupEqSumStatement
import Definitions.hex_b3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfFixedVectorsAdelicLevelNeBotOfLocalLevelStatement
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentLevelFixedVectorsNeBotStatement
import Definitions.hex_82.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelFormsStatement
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
namespace GlobalTheory.BCT
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.BCT


