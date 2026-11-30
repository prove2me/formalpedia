-- Prove2me | solution 1 for PI.WGL.capFacts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:37.058823+00:00
-- url     : https://prove2.me/submissions/c5b290f7-5b36-4a89-8542-0bd6d0db9d87

import Definitions.hex_05.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_IoPolDiagHw
import Definitions.hex_48.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_IoXiHw
import Theorems.hex_b7.hex_69.Thm_PI_WGL_capXi
import Theorems.hex_9b.hex_6c.Thm_PI_WGL_capScalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial
namespace PI.WGL
theorem _root_.solution (h3 : PI.HwIrred) (hx : XiFacts) : CapFacts := by
  intro n N h lam sg hI
  refine ⟨fun u => Formalism.REAL.qdet (capE h lam) u, ?_, ?_⟩
  · intro mu _ φ hφ s hs u
    exact capScalar h3 h lam mu φ hφ s hs u
  · intro u
    exact capXi hx h lam sg hI u
end PI.WGL
