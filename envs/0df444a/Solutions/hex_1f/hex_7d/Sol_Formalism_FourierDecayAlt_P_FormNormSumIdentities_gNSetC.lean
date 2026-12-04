-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.gNSetC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:08:10.02362+00:00
-- url     : https://prove2.me/submissions/043bc788-31c1-4c14-b734-1694d2256139

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Theorems.hex_b2.hex_e5.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_gNSetC_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution : GNSetC := by
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S p F v ε i hi a P Q hP hQ
  exact gNSetC_main S p F v ε i hi a P Q hP hQ
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
