-- Prove2me | Definitions.hex_f1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTwistCoresOverTrueColumns
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTwistCoresOverTrueColumns
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:33:33.620861+00:00
-- url     : https://prove2.me/theorems/f1dac125-432e-5df6-a9b2-131be2aeb5b3
-- title:
--   Good Twist Cores Over True Columns
-- statement:
--   Definitions and structural lemmas for Good Twist Cores Over True Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GoodTwistCoresOverTrueColumns.lean

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_7b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColViewOfBuilt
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
namespace GlobalTheory.Fc.Cv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Fc.Cv
end


