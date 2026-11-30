-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.maxAbelian_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:02:55.824528+00:00
-- url     : https://prove2.me/submissions/7ef9bff1-36e4-4c94-b938-a2c307d91bd6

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
variable [IsTopologicalGroup G]
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution (hLK : L ≤ K) : maxAbelian hLK ≤ K :=
  fun _ ⟨x, _, hx⟩ => hx ▸ x.2
end GroundTheory.LocalField.Abstract
