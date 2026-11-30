-- Prove2me | solution 1 for GroundTheory.Automorphic.iwasawaDelta_diagPos_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:08.002682+00:00
-- url     : https://prove2.me/submissions/3f810d04-9d62-491b-a767-c4ff9fc381b0

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_c9.hex_0d.Thm_GroundTheory_Automorphic_iwasawaDelta_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution (a : diagPosSubgroup n 𝕜) : iwasawaDelta (a : GL n 𝕜) ≠ 0 :=
  iwasawaDelta_ne_zero (diagPosSubgroup_le_upperPosSubgroup a.2)
end GroundTheory.Automorphic
