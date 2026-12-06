-- Prove2me | Definitions.hex_4a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfPowBdd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfPowBdd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:58:17.264476+00:00
-- url     : https://prove2.me/theorems/4a8b6953-2fc0-5a67-be14-08e30ac63196
-- title:
--   Trace Mem Of Pow Bdd
-- statement:
--   Definitions and structural lemmas for Trace Mem Of Pow Bdd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemOfPowBdd.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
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
namespace GlobalTheory.TraceBdd
end GlobalTheory.TraceBdd


