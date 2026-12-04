-- Prove2me | Definitions.hex_4a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableHaarVolOfLintegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableHaarVolOfLintegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:14:34.886082+00:00
-- url     : https://prove2.me/theorems/4a37e29b-b788-56fa-88f2-cdbf87463742
-- title:
--   Integrable Haar Vol Of Lintegral
-- statement:
--   Definitions and structural lemmas for Integrable Haar Vol Of Lintegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableHaarVolOfLintegral.lean

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
namespace GlobalTheory.GJTransfer
end GlobalTheory.GJTransfer


