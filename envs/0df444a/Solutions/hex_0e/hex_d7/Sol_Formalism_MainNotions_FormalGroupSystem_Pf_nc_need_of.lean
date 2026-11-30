-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nc_need_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:00:36.400742+00:00
-- url     : https://prove2.me/submissions/41625134-7ebb-4136-bc99-58bdf5e84a0d

import Definitions.hex_e4.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcModsub
import Definitions.hex_4d.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalClosedOfNeed
import Theorems.hex_b1.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_loc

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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (C₀ : ℝ) (h : nc_Need2 C₀) : nc_Need C₀ := by
  intro D L X Y K h1 h2 h3 h4 h5 hT hL u w hg hlog t0 ht0 j hj
  obtain ⟨hde, hpr⟩ := h D L X Y K h1 h2 h3 h4 h5 hT hL u w hg hlog t0 ht0 j hj
  exact ⟨nc_loc X Y K hT hL u w hg t0 ht0 j hj, hde, hpr⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
