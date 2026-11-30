-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.parameter_product_le_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:30:10.607435+00:00
-- url     : https://prove2.me/submissions/2e98e498-e302-4e6c-9e1b-fd9f27d5d5c1

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (x k Y2 Yb N La la X' : ℝ) (hx : 2 ≤ x) (hk0 : 0 ≤ k) (hYb0 : 0 ≤ Yb) (hN0 : 0 ≤ N) (hLa0 : 0 ≤ La)
    (hla0 : 0 ≤ la) (hk : k ≤ x ^ 6) (hY2 : Y2 = x ^ 26) (hYb : Yb ≤ x) (hN : N ≤ x ^ 3) (hLa : La ≤ x) (hla : la ≤ 2 * x)
    (hX : x ^ 39 ≤ X') : k * Y2 * Yb * N * La * la ≤ X' := by
  have hx0 : 0 ≤ x := by linarith
  subst hY2
  calc k * x ^ 26 * Yb * N * La * la ≤ x ^ 6 * x ^ 26 * x * x ^ 3 * x * (2 * x) := by gcongr
    _ = 2 * x ^ 38 := by ring
    _ ≤ x * x ^ 38 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = x ^ 39 := by ring
    _ ≤ X' := hX
end Formalism.MainNotions.AuxBlock8.Pf
