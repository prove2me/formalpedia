-- Prove2me | Definitions.hex_03.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefiniteUnitaryRationalInfConjLevelTer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefiniteUnitaryRationalInfConjLevelTer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T06:00:36.399651+00:00
-- url     : https://prove2.me/theorems/0321f7ad-a623-5498-b45d-3d5c15d321ca
-- title:
--   Finite Definite Unitary Rational Inf Conj Level Ter
-- statement:
--   Definitions and structural lemmas for Finite Definite Unitary Rational Inf Conj Level Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDefiniteUnitaryRationalInfConjLevelTer.lean

import Mathlib
import Definitions.hex_13.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefiniteUnitaryRationalInfConjLevelBis
import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelForms
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


