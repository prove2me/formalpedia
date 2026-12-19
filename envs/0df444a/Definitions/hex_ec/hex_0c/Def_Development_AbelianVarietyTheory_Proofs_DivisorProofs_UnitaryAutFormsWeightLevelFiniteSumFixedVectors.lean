-- Prove2me | Definitions.hex_ec.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAutFormsWeightLevelFiniteSumFixedVectors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAutFormsWeightLevelFiniteSumFixedVectors
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T14:45:15.210424+00:00
-- url     : https://prove2.me/theorems/ec0c3079-08b8-5378-a900-be3716c4f013
-- title:
--   Unitary Aut Forms Weight Level Finite Sum Fixed Vectors
-- statement:
--   Definitions and structural lemmas for Unitary Aut Forms Weight Level Finite Sum Fixed Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAutFormsWeightLevelFiniteSumFixedVectors.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalDefiniteUnitaryLevelForms
import Definitions.hex_bc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenProductOfLocalLevelsUnitaryStatement
import Definitions.hex_39.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWeiStatement
import Definitions.hex_e6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedVectorsIrreducibleSubrepDecompositionStatement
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


