-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:13:18.139004+00:00
-- url     : https://prove2.me/submissions/9bbf3700-b0a0-4af3-b801-8614fd332c8a

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {c C₀ X Y : ℝ} (h1 : |c| ≤ C₀) (hX : 0 ≤ X) (hXY : X ≤ Y) : c * X ≤ C₀ * Y := by
  nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self c)) hX, mul_nonneg (sub_nonneg.2 h1) hX,
    mul_nonneg ((abs_nonneg c).trans h1) (sub_nonneg.2 hXY)]
end Formalism.MainNotions.flipTwoThree
