-- Prove2me | Definitions.hex_42.hex_83.Def_Development_AutomorphicArithmetic_ThickFrames_TailLe
-- name    : Development_AutomorphicArithmetic_ThickFrames_TailLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T05:08:03.614476+00:00
-- url     : https://prove2.me/theorems/428314d3-839b-4558-8e83-bb1a3e4c6eab
-- title:
--   Tail Le
-- statement:
--   Definitions and structural lemmas for Tail Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThickFrames/TailLe.lean

import Definitions.hex_33.hex_ea.Def_Development_AutomorphicArithmetic_ThickFrames_MarkedLow
import Definitions.hex_49.hex_51.Def_Development_AutomorphicArithmetic_ThickFrames_expectationSpec
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChoiceOfTops
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.BernoulliSumsFrobeniusOrbits Formalism.G0


