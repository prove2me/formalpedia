-- Prove2me | Definitions.hex_4c.hex_7b.Def_CK_CKLaneN6_Sub_t024035_n10
-- name    : CK_CKLaneN6_Sub_t024035_n10
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T02:35:08.343546+00:00
-- url     : https://prove2.me/theorems/4c7ba9ea-02c9-43a6-af32-d634eff7a940
-- title:
--   Courtade–Kumar proof module `CKLaneN6.Sub3 (subtree 024035 combine node 10)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN6.Sub3 (subtree 024035 combine node 10)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN6.Sub3 (subtree 024035 combine node 10)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN6.Sub3 (subtree 024035 combine node 10) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN6/Sub3 (subtree 024035 combine node 10).lean)

import Definitions.hex_24.hex_d6.Def_CK_CKLaneN6_Sub_t024035_c02
import Definitions.hex_20.hex_76.Def_CK_CKLaneN6_Sub_t024035_c03

set_option autoImplicit false
namespace CKLaneN6.Asm
open CKLaneN6 CKLaneM05.FE8

theorem subOK_024035_n10 : ∀ q ∈ ArchTree.t024035.splR.splL.leavesR [4, 5, 5, 3, 0, 4, 2, 0], LeafOK (feBox q.1) :=
  PTree.forall_leavesR_spl ArchTree.t024035.splR.splL [4, 5, 5, 3, 0, 4, 2, 0] [4, 4, 5, 5, 3, 0, 4, 2, 0] [5, 4, 5, 5, 3, 0, 4, 2, 0] rfl rfl rfl subOK_024035_c02 subOK_024035_c03

end CKLaneN6.Asm


