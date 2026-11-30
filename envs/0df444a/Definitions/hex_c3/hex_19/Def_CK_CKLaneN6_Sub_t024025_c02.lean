-- Prove2me | Definitions.hex_c3.hex_19.Def_CK_CKLaneN6_Sub_t024025_c02
-- name    : CK_CKLaneN6_Sub_t024025_c02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T02:12:24.976607+00:00
-- url     : https://prove2.me/theorems/c319b515-8a34-4f3c-8549-e8b415a7969e
-- title:
--   Courtade–Kumar proof module `CKLaneN6.Sub (subtree 024025 chunk 02)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN6.Sub (subtree 024025 chunk 02)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN6.Sub (subtree 024025 chunk 02)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN6.Sub (subtree 024025 chunk 02) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN6/Sub (subtree 024025 chunk 02).lean)

import Definitions.hex_b3.hex_4c.Def_CK_CKLaneN6_Tree
import Definitions.hex_a5.hex_c8.Def_CK_CKLaneN6_AsmBase
import Definitions.hex_f7.hex_22.Def_CK_CKLaneN6_SubSplitBase
import Definitions.hex_c6.hex_0e.Def_CK_CKLaneN6_Cs_C0001

set_option autoImplicit false
namespace CKLaneN6.Asm
open CKLaneN6 CKLaneM05.FE8

set_option maxHeartbeats 0 in
theorem sub_024025_c02 : (ArchTree.t024025.splL.splR.splL.splL.leavesR [4, 4, 5, 4, 5, 2, 0, 4, 2, 0]).map Prod.fst =
    ((Cs.C0001.paths).drop 342).take 1444 :=
  pathsBeq_eq (by decide +kernel)

theorem subOK_024025_c02 : ∀ q ∈ ArchTree.t024025.splL.splR.splL.splL.leavesR [4, 4, 5, 4, 5, 2, 0, 4, 2, 0], LeafOK (feBox q.1) := by
  intro q hq
  have h1 : q.1 ∈ ((Cs.C0001.paths).drop 342).take 1444 := by
    rw [← sub_024025_c02]; exact List.mem_map_of_mem hq
  exact (Cs.C0001.leafOK) q.1 (List.mem_of_mem_drop (List.mem_of_mem_take h1))

end CKLaneN6.Asm


