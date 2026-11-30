-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.IsAbelianExtension.inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:02:31.903053+00:00
-- url     : https://prove2.me/submissions/ee596e8f-1aab-45f8-93ca-43acd6a75541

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
theorem _root_.solution {L' : OpenSubgroup G} (h : IsAbelianExtension K L)
    (h' : IsAbelianExtension K L') : IsAbelianExtension K (L ⊓ L') :=
  ⟨inf_le_left.trans h.le, fun _ hx => ⟨h.2 hx, h'.2 hx⟩⟩
end IsAbelianExtension
end GroundTheory.LocalField.Abstract
