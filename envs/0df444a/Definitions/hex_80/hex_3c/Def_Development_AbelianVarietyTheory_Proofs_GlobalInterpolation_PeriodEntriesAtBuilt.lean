-- Prove2me | Definitions.hex_80.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodEntriesAtBuilt
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodEntriesAtBuilt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T08:24:43.120299+00:00
-- url     : https://prove2.me/theorems/803c8b5e-0956-57ff-b3b1-5c54cd0a5453
-- title:
--   Period Entries At Built
-- statement:
--   Definitions and structural lemmas for Period Entries At Built, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PeriodEntriesAtBuilt.lean

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTwistCoresOverTrueColumnsStatement
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeColumnValuationsBundlePointsOverColumnStatement
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferencePeriodIntegralBundlePointsOfOverColumnsStatement
import Definitions.hex_3b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodsIntegralAtBundlePointsStatement
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferenceChainEvaluationBundlePointsOverColumnsAStatement
import Definitions.hex_ef.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainEvaluationRationalIntegralBundlePoinStatement
import Definitions.hex_86.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealSideColumnsCompatibleBundlePointsOverColumnsStatement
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Fc
end GlobalTheory.Fc


