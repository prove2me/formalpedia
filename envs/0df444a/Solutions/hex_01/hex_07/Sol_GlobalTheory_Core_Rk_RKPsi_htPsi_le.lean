-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RKPsi.htPsi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:19.221015+00:00
-- url     : https://prove2.me/submissions/4c375a6b-33eb-495d-96ff-d83785b7eec1

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
import Theorems.hex_ff.hex_22.Thm_GlobalTheory_Core_Rk_RKPsi_psi_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
namespace RKPsi
theorem _root_.solution (h : RKPsi D u) {t : ℝ} (ht : HtPsiLe D u t) : htPsi D u ≤ t :=
  ht.2 (RKPsi.psi_ne_zero D u h)
end RKPsi
end GlobalTheory.Core.Rk
