-- Prove2me | solution 1 for Formalism.MainNotions.J.served_orbits_band_bad_probability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:00:59.877444+00:00
-- url     : https://prove2.me/submissions/3f916fa3-f7cc-4a5d-b8e7-54f87bedea16

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Theorems.hex_25.hex_df.Thm_Formalism_MainNotions_G_served_orbits_in_set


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
theorem _root_.solution (Gi : Inst D L) (K : Consts) (Cb : ℝ) (h33 : Formalism.MainNotions.CornerGLContinuity.OrdersLargePrimeBound D L K)
    (h32 : Formalism.MainNotions.CornerGLContinuity.BadPrimeBound D L Gi Cb) : Formalism.MainNotions.LocalQuadraticParts.adm20 Gi K Cb :=
  ⟨served_orbits_in_set Gi K _ _, h33.2.2.2.1, h32⟩
end Formalism.MainNotions.J
