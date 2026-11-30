-- Prove2me | Definitions.hex_14.hex_5a.Def_Development_AutomorphicArithmetic_ThickFrames_topsChoiceH
-- name    : Development_AutomorphicArithmetic_ThickFrames_topsChoiceH
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:16:00.621213+00:00
-- url     : https://prove2.me/theorems/145a5d33-3224-5d04-95ba-0618bbd5d2eb
-- title:
--   tops Choice H
-- statement:
--   Definitions and structural lemmas for tops Choice H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThickFrames/topsChoiceH.lean

import Definitions.hex_33.hex_ea.Def_Development_AutomorphicArithmetic_ThickFrames_MarkedLow
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_0c.hex_c3.Def_Development_AutomorphicArithmetic_ThickFrames_topsBase
import Theorems.hex_5c.hex_9d.Thm_UpperTheory_BernoulliSumsFrobeniusOrbits_topsBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.BernoulliSumsFrobeniusOrbits Formalism.G0
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX


