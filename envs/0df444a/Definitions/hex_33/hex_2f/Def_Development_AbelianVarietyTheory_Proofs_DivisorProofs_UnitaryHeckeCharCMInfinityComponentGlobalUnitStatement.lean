-- Prove2me | Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMInfinityComponentGlobalUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMInfinityComponentGlobalUnitStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:59:28.174774+00:00
-- url     : https://prove2.me/theorems/332fe21a-04d4-5d25-8974-091d0df075ca
-- title:
--   Unitary Hecke Char CMInfinity Component Global Unit Statement
-- statement:
--   Definitions and structural lemmas for Unitary Hecke Char CMInfinity Component Global Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeCharCMInfinityComponentGlobalUnitStatement.lean

import Mathlib
import Definitions.hex_6c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMInfinityComponentGlobalUnit
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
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


