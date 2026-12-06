-- Prove2me | Definitions.hex_d1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryVolumeEqRankMassAllSignatures
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryVolumeEqRankMassAllSignatures
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:03:31.597065+00:00
-- url     : https://prove2.me/theorems/d130ea31-3ead-5094-934f-5fea945f2be9
-- title:
--   Unitary Volume Eq Rank Mass All Signatures
-- statement:
--   Definitions and structural lemmas for Unitary Volume Eq Rank Mass All Signatures, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryVolumeEqRankMassAllSignatures.lean

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_5c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassStdAll
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoubleCosetsMassLevel
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NegGram
import Definitions.hex_76.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolEqMassSelfDualRankGeTwoStatement
import Definitions.hex_b4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianSpaceOppositeFormSignatureConditionStatement
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeNegativeDefiniteEqOppositeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Glob
end GlobalTheory.Glob


