-- Prove2me | Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:33:17.704495+00:00
-- url     : https://prove2.me/theorems/0268a3ae-b795-5bac-ae23-5682f0fd31c7
-- title:
--   Indefinite Scale Theta Sum
-- statement:
--   Definitions and structural lemmas for Indefinite Scale Theta Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteScaleThetaSum.lean

import Mathlib
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualFramesNormalAtLevelPlacesOfCharFrame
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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FramesAtReal
end GlobalTheory.FramesAtReal


