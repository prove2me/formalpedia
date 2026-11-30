-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.IsAbelianExtension.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:40:14.084029+00:00
-- url     : https://prove2.me/submissions/dee3c9ce-8fda-4c0b-a296-98108f60b6d8

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K L : OpenSubgroup G}
namespace GroundTheory.LocalField.Abstract
namespace IsAbelianExtension
theorem _root_.solution {H : OpenSubgroup G} (h : IsAbelianExtension K L) (hLH : L ≤ H)
    (hHK : H ≤ K) : IsAbelianExtension K H :=
  ⟨hHK, fun _ hx => hLH (h.2 hx)⟩
end IsAbelianExtension
end GroundTheory.LocalField.Abstract
