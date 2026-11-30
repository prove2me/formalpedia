-- Prove2me | Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurable
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:39:12.42606+00:00
-- url     : https://prove2.me/theorems/b870df8b-b0b7-598c-96ad-7690ce56472d
-- title:
--   Two Flags Gram Number And Fibre Sets Measurable
-- statement:
--   Definitions and structural lemmas for Two Flags Gram Number And Fibre Sets Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberAndFibreSetsMeasurable.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengths
import Definitions.hex_9f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagGramNumberNormalizedIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.YMeas
end GlobalTheory.Amp.YMeas


