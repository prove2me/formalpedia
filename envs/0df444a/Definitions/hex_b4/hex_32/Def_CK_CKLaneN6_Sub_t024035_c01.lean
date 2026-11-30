-- Prove2me | Definitions.hex_b4.hex_32.Def_CK_CKLaneN6_Sub_t024035_c01
-- name    : CK_CKLaneN6_Sub_t024035_c01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T02:23:35.137587+00:00
-- url     : https://prove2.me/theorems/b43287de-638d-4b27-abec-8842090ee753
-- title:
--   Courtade–Kumar proof module `CKLaneN6.Sub (subtree 024035 chunk 01)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN6.Sub (subtree 024035 chunk 01)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN6.Sub (subtree 024035 chunk 01)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN6.Sub (subtree 024035 chunk 01) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN6/Sub (subtree 024035 chunk 01).lean)

import Definitions.hex_b3.hex_4c.Def_CK_CKLaneN6_Tree
import Definitions.hex_a5.hex_c8.Def_CK_CKLaneN6_AsmBase
import Definitions.hex_f7.hex_22.Def_CK_CKLaneN6_SubSplitBase
import Definitions.hex_85.hex_c7.Def_CK_CKLaneN6_Cs_C0002

set_option autoImplicit false
namespace CKLaneN6.Asm
open CKLaneN6 CKLaneM05.FE8

set_option maxHeartbeats 0 in
theorem sub_024035_c01 : (ArchTree.t024035.splL.splR.leavesR [5, 4, 5, 3, 0, 4, 2, 0]).map Prod.fst =
    ((Cs.C0002.paths).drop 1426).take 1733 :=
  pathsBeq_eq (by decide +kernel)

theorem subOK_024035_c01 : ∀ q ∈ ArchTree.t024035.splL.splR.leavesR [5, 4, 5, 3, 0, 4, 2, 0], LeafOK (feBox q.1) := by
  intro q hq
  have h1 : q.1 ∈ ((Cs.C0002.paths).drop 1426).take 1733 := by
    rw [← sub_024035_c01]; exact List.mem_map_of_mem hq
  exact (Cs.C0002.leafOK) q.1 (List.mem_of_mem_drop (List.mem_of_mem_take h1))

end CKLaneN6.Asm


