-- Prove2me | Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightRequirementOfValidStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightRequirementOfValidStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:46:00.760611+00:00
-- url     : https://prove2.me/theorems/aa74b131-52dc-5b7c-90e3-6a3f430b1035
-- title:
--   Weight Requirement Of Valid Statement
-- statement:
--   Definitions and structural lemmas for Weight Requirement Of Valid Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightRequirementOfValidStatement.lean

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightRequirementOfValid
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField


