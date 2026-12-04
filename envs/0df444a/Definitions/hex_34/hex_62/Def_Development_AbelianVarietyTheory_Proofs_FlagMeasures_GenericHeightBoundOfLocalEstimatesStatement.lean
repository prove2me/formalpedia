-- Prove2me | Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericHeightBoundOfLocalEstimatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericHeightBoundOfLocalEstimatesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:18:24.729005+00:00
-- url     : https://prove2.me/theorems/3462b5a6-861f-5470-ad1e-1702240691f6
-- title:
--   Generic Height Bound Of Local Estimates Statement
-- statement:
--   Definitions and structural lemmas for Generic Height Bound Of Local Estimates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericHeightBoundOfLocalEstimatesStatement.lean

import Mathlib
import Definitions.hex_68.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericHeightBoundOfLocalEstimates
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


