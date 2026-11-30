-- Prove2me | solution 1 for Formalism.MainNotions.J.family_served_orbits_band
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:49.253185+00:00
-- url     : https://prove2.me/submissions/bdbb67a0-1e92-42a3-a0b9-5aecdd923210

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Theorems.hex_1e.hex_ff.Thm_Formalism_MainNotions_J_served_orbits_band_bad_probability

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h33 : Formalism.MainNotions.CornerGLContinuity.FamilyOrdersLargePrimeBoundConstant Fm) (h32 : Formalism.MainNotions.CornerGLContinuity.FamilyBadPrimeBound Fm) :
    Formalism.MainNotions.LocalQuadraticParts.G3BoundFamily Fm := by
  obtain ⟨x0, h0⟩ := h33
  obtain ⟨Cb, _, x1, h1⟩ := h32
  exact ⟨Cb, max x0 x1, fun x hx i => served_orbits_band_bad_probability _ _ Cb (h0 x (le_trans (le_max_left _ _) hx) i)
    (h1 x (le_trans (le_max_right _ _) hx) i)⟩
end Formalism.MainNotions.J
