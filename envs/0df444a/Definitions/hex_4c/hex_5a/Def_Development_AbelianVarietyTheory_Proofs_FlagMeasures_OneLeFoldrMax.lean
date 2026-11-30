-- Prove2me | Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeFoldrMax
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeFoldrMax
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:37.827134+00:00
-- url     : https://prove2.me/theorems/4c5afbc6-a75a-50d3-b5b8-71df509bfa99
-- title:
--   One Le Foldr Max
-- statement:
--   Definitions and structural lemmas for One Le Foldr Max, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeFoldrMax.lean

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_2b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeAbsolutelyConvergentOperatorNormLeStatement
import Definitions.hex_51.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantMomentBoundBothSidesStatement
import Definitions.hex_ef.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureEqNormalFormRootMeasureStatement
import Definitions.hex_60.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellPointBlockEndsLeadingMinorsStatement
import Definitions.hex_e7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataBothAmplitudeSidesStatement
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHypsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.AbsRange
end GlobalTheory.Amp.AbsRange


