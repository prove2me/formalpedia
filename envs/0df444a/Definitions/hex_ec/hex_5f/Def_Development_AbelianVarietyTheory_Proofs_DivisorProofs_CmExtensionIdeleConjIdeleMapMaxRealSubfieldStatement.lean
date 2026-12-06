-- Prove2me | Definitions.hex_ec.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionIdeleConjIdeleMapMaxRealSubfieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionIdeleConjIdeleMapMaxRealSubfieldStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:13:23.591373+00:00
-- url     : https://prove2.me/theorems/ec5f3715-b6e7-5275-8359-56a11f8b9d64
-- title:
--   Cm Extension Idele Conj Idele Map Max Real Subfield Statement
-- statement:
--   Definitions and structural lemmas for Cm Extension Idele Conj Idele Map Max Real Subfield Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmExtensionIdeleConjIdeleMapMaxRealSubfieldStatement.lean

import Mathlib
import Definitions.hex_8f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionIdeleConjIdeleMapMaxRealSubfield
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleMemNsUnits
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommGroupDivEqMulDivMulInvDiv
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


