-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.arith_auser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:36.804094+00:00
-- url     : https://prove2.me/submissions/605d9e8b-54b7-4bd6-9921-edd50be92ddf

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_71.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableBlockIntegrand
import Definitions.hex_df.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntCut
import Definitions.hex_73.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_YGSlice
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_a2.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCongrRight
import Definitions.hex_ec.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceAtApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory Filter
noncomputable section
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (RR As X a : ℝ) (hR1 : 1 ≤ RR) (hX0 : 0 ≤ X) (hX : 11 * X + 5 ≤ As)
    (ha : 128 * RR ^ 3 * As ≤ a) : 127 * RR ^ 3 * X + 1 ≤ a := by
  have hR3 : 1 ≤ RR ^ 3 := one_le_pow₀ hR1
  have h1 : 128 * RR ^ 3 * (11 * X + 5) ≤ 128 * RR ^ 3 * As :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  nlinarith
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
