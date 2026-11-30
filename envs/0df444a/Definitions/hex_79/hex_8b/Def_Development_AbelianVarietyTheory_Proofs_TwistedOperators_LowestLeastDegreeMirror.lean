-- Prove2me | Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestLeastDegreeMirror
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestLeastDegreeMirror
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:07:19.540427+00:00
-- url     : https://prove2.me/theorems/798b5d56-ef0f-4d71-8fad-9a8a1c48d362
-- title:
--   Lowest Least Degree Mirror
-- statement:
--   Definitions and structural lemmas for Lowest Least Degree Mirror, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestLeastDegreeMirror.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_9b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegWBlattnerLeOfBlattnerConeStatement
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockInUnitarySStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
namespace GlobalTheory.LeastDegree
end GlobalTheory.LeastDegree


