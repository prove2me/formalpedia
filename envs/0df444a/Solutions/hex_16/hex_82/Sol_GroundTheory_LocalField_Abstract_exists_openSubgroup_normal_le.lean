-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.exists_openSubgroup_normal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:19.143925+00:00
-- url     : https://prove2.me/submissions/6ccee54e-7513-44bc-a256-796350ea740c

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
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (L : OpenSubgroup G) :
    ∃ N : OpenSubgroup G, N ≤ L ∧ (N : Subgroup G).Normal := by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one L.isOpen L.one_mem
  exact ⟨U.toOpenSubgroup, fun x hx => hU hx, U.isNormal'⟩
end GroundTheory.LocalField.Abstract
