-- Prove2me | Definitions.hex_a7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsometryUniqueOnOrthModIsotropic
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsometryUniqueOnOrthModIsotropic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:52:12.437761+00:00
-- url     : https://prove2.me/theorems/a79c3423-323a-59aa-b064-8e2a8bc2304d
-- title:
--   Pair Isometry Unique On Orth Mod Isotropic
-- statement:
--   Definitions and structural lemmas for Pair Isometry Unique On Orth Mod Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PairIsometryUniqueOnOrthModIsotropic.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_7b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDenominatorOfFg
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.BetaUniq
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end GlobalTheory.LoopC.BetaUniq
namespace GlobalTheory.LoopC.BetaUniq
end GlobalTheory.LoopC.BetaUniq


