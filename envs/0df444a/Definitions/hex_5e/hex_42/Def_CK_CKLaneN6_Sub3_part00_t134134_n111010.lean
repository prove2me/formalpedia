-- Prove2me | Definitions.hex_5e.hex_42.Def_CK_CKLaneN6_Sub3_part00_t134134_n111010
-- name    : CK_CKLaneN6_Sub3_part00_t134134_n111010
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T19:13:43.600277+00:00
-- url     : https://prove2.me/theorems/5e4259af-b5a3-478b-a3f5-3f2cbba915a6
-- title:
--   Courtade–Kumar proof module `CKLaneN6.Sub3 (subtree 134134 combine node 111010)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN6.Sub3 (subtree 134134 combine node 111010)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN6.Sub3 (subtree 134134 combine node 111010)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN6.Sub3 (subtree 134134 combine node 111010) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN6/Sub3 (subtree 134134 combine node 111010).lean)

import Definitions.hex_5f.hex_ef.Def_CK_CKLaneN6_Sub3_part00_t134134_n1110100
import Definitions.hex_b9.hex_1b.Def_CK_CKLaneN6_Sub3_part00_t134134_n1110101

set_option autoImplicit false
namespace CKLaneN6.Asm
open CKLaneN6 CKLaneM05.FE8

theorem subOK_134134_n111010 : ∀ q ∈ ArchTree.t134134.splR.splR.splR.splL.splR.splL.leavesR [4, 3, 4, 1, 3, 1, 4, 3, 1, 4, 3, 1], LeafOK (feBox q.1) :=
  PTree.forall_leavesR_spl ArchTree.t134134.splR.splR.splR.splL.splR.splL [4, 3, 4, 1, 3, 1, 4, 3, 1, 4, 3, 1] [0, 4, 3, 4, 1, 3, 1, 4, 3, 1, 4, 3, 1] [1, 4, 3, 4, 1, 3, 1, 4, 3, 1, 4, 3, 1] rfl rfl rfl subOK_134134_n1110100 subOK_134134_n1110101

end CKLaneN6.Asm


