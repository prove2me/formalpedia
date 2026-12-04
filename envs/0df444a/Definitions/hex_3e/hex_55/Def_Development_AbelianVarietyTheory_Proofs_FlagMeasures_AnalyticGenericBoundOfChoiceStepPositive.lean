-- Prove2me | Definitions.hex_3e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnalyticGenericBoundOfChoiceStepPositive
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnalyticGenericBoundOfChoiceStepPositive
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:20.792723+00:00
-- url     : https://prove2.me/theorems/3e554609-ff93-54fc-afa1-83c3987de375
-- title:
--   Analytic Generic Bound Of Choice Step Positive
-- statement:
--   Definitions and structural lemmas for Analytic Generic Bound Of Choice Step Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnalyticGenericBoundOfChoiceStepPositive.lean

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
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna GlobalTheory.SnPos
namespace GlobalTheory.SnPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.SnPos


