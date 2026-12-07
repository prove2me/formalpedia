-- Prove2me | Definitions.hex_1c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserCompactPartLeIntegralAlmostAll
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserCompactPartLeIntegralAlmostAll
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:06:35.198844+00:00
-- url     : https://prove2.me/theorems/1ce33536-bbe6-5ed8-8f9d-3611cce1084d
-- title:
--   Centraliser Compact Part Le Integral Almost All
-- statement:
--   Definitions and structural lemmas for Centraliser Compact Part Le Integral Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserCompactPartLeIntegralAlmostAll.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
import Definitions.hex_f6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSumPowOfCommuteStatement
import Definitions.hex_68.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EntryMemSubringOfTraceGramUnitStatement
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTracePowGramNeZeroStatement
import Definitions.hex_2b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfPowBddStatement
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEntriesOfIsCompactClosureZpowersUnitaryStatement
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
namespace GlobalTheory.BCT.GoodCpt
end GlobalTheory.BCT.GoodCpt


