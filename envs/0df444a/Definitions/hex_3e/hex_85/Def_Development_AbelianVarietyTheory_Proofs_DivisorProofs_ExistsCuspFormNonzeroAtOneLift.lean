-- Prove2me | Definitions.hex_3e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormNonzeroAtOneLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormNonzeroAtOneLift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T21:13:34.280167+00:00
-- url     : https://prove2.me/theorems/3e85ee5f-62fe-5ee1-8300-c15612fcb521
-- title:
--   Exists Cusp Form Nonzero At One Lift
-- statement:
--   Definitions and structural lemmas for Exists Cusp Form Nonzero At One Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspFormNonzeroAtOneLift.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUpperLevelSubgroupComponentStatement
import Definitions.hex_77.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperLevelIsUnitaryStabiliserBothLatticesStatement
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallySplitPrimeUpperLevelUnipotentStatement
import Definitions.hex_57.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperLevelTrivialDefiniteNoContractionStatement
import Definitions.hex_2f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetPowerSectionNeZeroDefiniteStatement
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeBallNoContractionUnitaryUpperLevelStatement
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitInterpolationDetWeightFreeBallIndefiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
namespace GlobalTheory.LiftInterp
end GlobalTheory.LiftInterp


