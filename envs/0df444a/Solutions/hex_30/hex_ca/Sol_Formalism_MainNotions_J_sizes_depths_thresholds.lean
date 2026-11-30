-- Prove2me | solution 1 for Formalism.MainNotions.J.sizes_depths_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:11.403322+00:00
-- url     : https://prove2.me/submissions/ae664d69-b609-434e-922f-0b62ad94fb4d

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution (Gi : Inst D L) (K : Consts) (C bo : ℝ) (h1 : Formalism.MainNotions.CornerGLContinuity.CutSizes D L Gi K C)
    (h2 : Formalism.MainNotions.CornerGLContinuity.WeightSumBound D L C bo) (h3 : ExcSplit L) : Formalism.MainNotions.LocalQuadraticParts.HerrCocycleExtensionClass Gi K C bo :=
  ⟨h1, h2, h3⟩
end Formalism.MainNotions.J
