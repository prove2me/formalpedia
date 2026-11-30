-- Prove2me | Definitions.hex_15.hex_74.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AbsOfRange
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AbsOfRange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:43:51.859086+00:00
-- url     : https://prove2.me/theorems/157475ca-2feb-5c7c-a9bd-156a797c71f5
-- title:
--   Abs Of Range
-- statement:
--   Definitions and structural lemmas for Abs Of Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AbsOfRange.lean

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.RangeModel
example : @HypZ = @Formalism.MainNotions.S.Cnt.Hyp0 := rfl
example : @MomIn = @Formalism.MainNotions.S.UnitaryVolumeMass.stMOM := rfl
example : @SchurSt = @Formalism.MainNotions.S.UnitaryVolumeMass.stSchur := rfl
end GlobalTheory.Amp.RangeModel


