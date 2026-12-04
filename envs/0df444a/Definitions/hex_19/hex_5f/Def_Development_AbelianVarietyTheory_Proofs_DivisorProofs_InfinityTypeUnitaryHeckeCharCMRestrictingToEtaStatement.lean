-- Prove2me | Definitions.hex_19.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinityTypeUnitaryHeckeCharCMRestrictingToEtaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinityTypeUnitaryHeckeCharCMRestrictingToEtaStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:34:23.056608+00:00
-- url     : https://prove2.me/theorems/195f5274-ca4e-58fc-880c-f4dd1c554cd3
-- title:
--   Infinity Type Unitary Hecke Char CMRestricting To Eta Statement
-- statement:
--   Definitions and structural lemmas for Infinity Type Unitary Hecke Char CMRestricting To Eta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinityTypeUnitaryHeckeCharCMRestrictingToEtaStatement.lean

import Mathlib
import Definitions.hex_45.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinityTypeUnitaryHeckeCharCMRestrictingToEta
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleMemNsUnits
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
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


