-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.restPlaces_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:58:29.643117+00:00
-- url     : https://prove2.me/submissions/a9680c29-db9c-4022-891c-66fda1d524d4

import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_85.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm
import Theorems.hex_66.hex_27.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_places_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
variable {X Y}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : KernelProductForm X Y D) : RestPlaces X Y D := by
  intro hA j hj i0 gP hLow La La' h1 h2 φ I n
  obtain ⟨U1, hU1, e⟩ := h hA j hj La La' h1 h2 φ
  rw [e]
  have := en_places_add X Y j i0 gP hLow U1 hU1 I n
  push_cast at this
  exact this
end Formalism.MainNotions.FormalGroupSystem.Pf
