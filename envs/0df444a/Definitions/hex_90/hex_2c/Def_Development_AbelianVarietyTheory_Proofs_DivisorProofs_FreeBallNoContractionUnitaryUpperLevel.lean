-- Prove2me | Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeBallNoContractionUnitaryUpperLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeBallNoContractionUnitaryUpperLevel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T13:14:43.427486+00:00
-- url     : https://prove2.me/theorems/902c9208-a6ba-53af-989c-8ac1f58a7893
-- title:
--   Free Ball No Contraction Unitary Upper Level
-- statement:
--   Definitions and structural lemmas for Free Ball No Contraction Unitary Upper Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeBallNoContractionUnitaryUpperLevel.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Definitions.hex_94.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnipotentUnitaryElementIsOneProofStatement
import Definitions.hex_a4.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
namespace GlobalTheory.FreeBallAt
open GlobalTheory.Up GlobalTheory.Up.BallExPf
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.FreeBallAt


