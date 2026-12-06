-- Prove2me | Definitions.hex_05.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsOpenSubgroupAdicUnitsNoRootsOfUnityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsOpenSubgroupAdicUnitsNoRootsOfUnityStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:11:43.581321+00:00
-- url     : https://prove2.me/theorems/05134efe-1fa7-5493-92b0-b3a6353d0279
-- title:
--   Exists Is Open Subgroup Adic Units No Roots Of Unity Statement
-- statement:
--   Definitions and structural lemmas for Exists Is Open Subgroup Adic Units No Roots Of Unity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsOpenSubgroupAdicUnitsNoRootsOfUnityStatement.lean

import Mathlib
import Definitions.hex_21.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsOpenSubgroupAdicUnitsNoRootsOfUnity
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


