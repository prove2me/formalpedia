-- Prove2me | Definitions.hex_5e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSumPowOfCommute
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSumPowOfCommute
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:04:37.920231+00:00
-- url     : https://prove2.me/theorems/5e4b24fd-9603-51af-8c31-88bedff74fee
-- title:
--   Exists Eq Sum Pow Of Commute
-- statement:
--   Definitions and structural lemmas for Exists Eq Sum Pow Of Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSumPowOfCommute.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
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
namespace GlobalTheory.SepCommutant
end GlobalTheory.SepCommutant


