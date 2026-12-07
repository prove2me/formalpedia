-- Prove2me | Definitions.hex_b2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfNormalisedStepsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfNormalisedStepsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:11.187567+00:00
-- url     : https://prove2.me/theorems/b2262abe-eff4-56f9-b13f-004f23003dd1
-- title:
--   Equal Word Generic Bound Of Normalised Steps Statement
-- statement:
--   Definitions and structural lemmas for Equal Word Generic Bound Of Normalised Steps Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqualWordGenericBoundOfNormalisedStepsStatement.lean

import Mathlib
import Definitions.hex_f2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfNormalisedSteps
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


