-- Prove2me | solution 1 for Formalism.L2.G.instRec_fillG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:56.168454+00:00
-- url     : https://prove2.me/submissions/7c7cfc86-ccab-41dc-85dc-3b38fcf0d060

import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
import Theorems.hex_6b.hex_f5.Thm_Formalism_L2_G_instRec_fill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G Formalism.MainNotions.Inhab
variable {D : D7}
namespace Formalism.L2.G
theorem _root_.solution (L : SizeData₂ D) (K : Consts) (Ce : ℝ) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t : HH D) :
    fillG (instRec L K Ce) (bL L) j (false, t) = wj D j (D.eTau.symm (tau1P D.R.toFrame t)) - kaJ D j := by
  unfold fillG
  rw [instRec_fill L K Ce j hj (D.eTau.symm (tau1P D.R.toFrame t)) (false, t)
    (by rw [Equiv.apply_symm_apply, plGG_false]; rfl)]
end Formalism.L2.G
