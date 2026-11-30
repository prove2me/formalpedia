-- Prove2me | Definitions.hex_56.hex_bd.Def_CK_CKLaneG3_S_C0_B13_q00_q00_q00_l01
-- name    : CK_CKLaneG3_S_C0_B13_q00_q00_q00_l01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-09T09:15:29.870796+00:00
-- url     : https://prove2.me/theorems/56bda3a9-8106-4559-b515-e32ec390e7b1
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.C0.B13 (subtrees SH)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.C0.B13 (subtrees SH)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.C0.B13 (subtrees SH)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.C0.B13 (subtrees SH) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/C0/B13 (subtrees SH).lean)

import Definitions.hex_57.hex_f0.Def_CK_CKLaneE_NLSB145__5
import Definitions.hex_84.hex_90.Def_CK_CKLaneE_NLSB150__5
import Definitions.hex_b4.hex_ea.Def_CK_CKLaneE_NLSB155__5
import Definitions.hex_25.hex_1e.Def_CK_CKLaneE_NLSB160__6
import Definitions.hex_c1.hex_6a.Def_CK_CKLaneE_NLSB166__6
import Definitions.hex_7f.hex_0d.Def_CK_CKLaneE_NLSB188__4
import Definitions.hex_1f.hex_c1.Def_CK_CKLaneE_NLSB192__5
import Definitions.hex_79.hex_3e.Def_CK_CKLaneE_NLSB197__5
import Definitions.hex_67.hex_88.Def_CK_CKLaneE_NLSB213__5

set_option autoImplicit false
set_option maxRecDepth 100000

/-! Sub-list 1 of `CKLaneG3.S.C0.B13.SH` (split by split_listdef.py; elements verbatim, in order). -/

namespace CKLaneG3.S.C0.B13

noncomputable def SH_l01 : List (List (List ℕ)) :=
  [CKLaneE.NLSB147.paths,
   CKLaneE.NLSB148.paths,
   CKLaneE.NLSB149.paths,
   CKLaneE.NLSB150.paths,
   CKLaneE.NLSB151.paths,
   CKLaneE.NLSB152.paths,
   CKLaneE.NLSB153.paths,
   CKLaneE.NLSB154.paths,
   CKLaneE.NLSB155.paths,
   CKLaneE.NLSB156.paths,
   CKLaneE.NLSB157.paths,
   CKLaneE.NLSB158.paths,
   CKLaneE.NLSB159.paths,
   CKLaneE.NLSB160.paths,
   CKLaneE.NLSB161.paths,
   CKLaneE.NLSB162.paths,
   CKLaneE.NLSB165.paths,
   CKLaneE.NLSB166.paths,
   CKLaneE.NLSB167.paths,
   CKLaneE.NLSB189.paths,
   CKLaneE.NLSB190.paths,
   CKLaneE.NLSB191.paths,
   CKLaneE.NLSB192.paths,
   CKLaneE.NLSB193.paths,
   CKLaneE.NLSB194.paths,
   CKLaneE.NLSB195.paths,
   CKLaneE.NLSB196.paths,
   CKLaneE.NLSB197.paths,
   CKLaneE.NLSB198.paths,
   CKLaneE.NLSB199.paths,
   CKLaneE.NLSB213.paths,
   CKLaneE.NLSB214.paths]

end CKLaneG3.S.C0.B13


