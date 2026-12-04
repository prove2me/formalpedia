-- Prove2me | Definitions.hex_64.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharCMEtaLocalEqNegOnePowValInertStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharCMEtaLocalEqNegOnePowValInertStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:39:25.221525+00:00
-- url     : https://prove2.me/theorems/647664ae-6a61-5ab1-94ea-ca6956719bb9
-- title:
--   Hecke Char CMEta Local Eq Neg One Pow Val Inert Statement
-- statement:
--   Definitions and structural lemmas for Hecke Char CMEta Local Eq Neg One Pow Val Inert Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharCMEtaLocalEqNegOnePowValInertStatement.lean

import Mathlib
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharCMEtaLocalEqNegOnePowValInert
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


