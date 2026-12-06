-- Prove2me | Definitions.hex_87.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentLevelFixedVectorsNeBot
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentLevelFixedVectorsNeBot
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:12:59.625594+00:00
-- url     : https://prove2.me/theorems/876e3742-bb97-53f0-8fee-5f9d8d26481e
-- title:
--   Local Component Level Fixed Vectors Ne Bot
-- statement:
--   Definitions and structural lemmas for Local Component Level Fixed Vectors Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalComponentLevelFixedVectorsNeBot.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_9e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorAtSplitPlaceIsoty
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
noncomputable section
namespace GlobalTheory.BCT.LocFix
end GlobalTheory.BCT.LocFix


