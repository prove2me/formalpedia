-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.lattice_service_of_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:49:08.960693+00:00
-- url     : https://prove2.me/submissions/26a02500-ef8f-49d2-a8d7-fab642cf644f

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (G : GAtP p) (h0 : 0 < G.P.nV) (hA : Adm6 D G) : Conclusion6 D G := by
  obtain ⟨h9, h10, h12, h13, h3⟩ := hA
  obtain ⟨hs1, hs2⟩ := h10
  obtain ⟨h12a, h12b⟩ := h12
  intro VV t Sv Dd cStar S m κ V' hm hS hLP hsat hSig
  exact core D G ⟨0, h0⟩ G.e hs1 hs2 h9 h12a h12b h13 VV t Sv Dd cStar S m κ V' hm hS hLP hsat hSig
end Formalism.MainNotions.FormalGroupSystem.Pf
