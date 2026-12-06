-- Prove2me | Definitions.hex_38.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnalyticConstantGenericBoundOfNormalisedStepsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnalyticConstantGenericBoundOfNormalisedStepsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:10:26.117053+00:00
-- url     : https://prove2.me/theorems/38a39a09-4a77-5155-8436-1b428a4c84da
-- title:
--   Analytic Constant Generic Bound Of Normalised Steps Statement
-- statement:
--   Definitions and structural lemmas for Analytic Constant Generic Bound Of Normalised Steps Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnalyticConstantGenericBoundOfNormalisedStepsStatement.lean

import Mathlib
import Definitions.hex_4e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnalyticConstantGenericBoundOfNormalisedSteps
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_91.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqWire
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna GlobalTheory.SnPos


