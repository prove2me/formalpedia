-- Prove2me | Definitions.hex_74.hex_21.Def_CK_CKLaneG3_S_C0_B13_q00_q00_q00_l00
-- name    : CK_CKLaneG3_S_C0_B13_q00_q00_q00_l00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T18:55:45.473779+00:00
-- url     : https://prove2.me/theorems/742134c7-c82b-4f1f-ba22-8abacb2630ac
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

import Definitions.hex_39.hex_2a.Def_CK_CKLaneE_NLSB052__4
import Definitions.hex_4c.hex_ec.Def_CK_CKLaneE_NLSB056__6
import Definitions.hex_bb.hex_f2.Def_CK_CKLaneE_NLSB062__4
import Definitions.hex_43.hex_f6.Def_CK_CKLaneE_NLSB121__5
import Definitions.hex_45.hex_3c.Def_CK_CKLaneE_NLSB126__5
import Definitions.hex_a8.hex_63.Def_CK_CKLaneE_NLSB131__6
import Definitions.hex_b8.hex_7b.Def_CK_CKLaneE_NLSB137__5
import Definitions.hex_e4.hex_2d.Def_CK_CKLaneE_NLSB142__3
import Definitions.hex_57.hex_f0.Def_CK_CKLaneE_NLSB145__5

set_option autoImplicit false
set_option maxRecDepth 100000

/-! Sub-list 0 of `CKLaneG3.S.C0.B13.SH` (split by split_listdef.py; elements verbatim, in order). -/

namespace CKLaneG3.S.C0.B13

noncomputable def SH_l00 : List (List (List ℕ)) :=
  [CKLaneE.NLSB055.paths,
   CKLaneE.NLSB057.paths,
   CKLaneE.NLSB058.paths,
   CKLaneE.NLSB059.paths,
   CKLaneE.NLSB060.paths,
   CKLaneE.NLSB061.paths,
   CKLaneE.NLSB062.paths,
   CKLaneE.NLSB063.paths,
   CKLaneE.NLSB064.paths,
   CKLaneE.NLSB121.paths,
   CKLaneE.NLSB125.paths,
   CKLaneE.NLSB126.paths,
   CKLaneE.NLSB127.paths,
   CKLaneE.NLSB128.paths,
   CKLaneE.NLSB129.paths,
   CKLaneE.NLSB130.paths,
   CKLaneE.NLSB131.paths,
   CKLaneE.NLSB132.paths,
   CKLaneE.NLSB133.paths,
   CKLaneE.NLSB134.paths,
   CKLaneE.NLSB135.paths,
   CKLaneE.NLSB136.paths,
   CKLaneE.NLSB137.paths,
   CKLaneE.NLSB138.paths,
   CKLaneE.NLSB139.paths,
   CKLaneE.NLSB140.paths,
   CKLaneE.NLSB141.paths,
   CKLaneE.NLSB142.paths,
   CKLaneE.NLSB143.paths,
   CKLaneE.NLSB144.paths,
   CKLaneE.NLSB145.paths,
   CKLaneE.NLSB146.paths]

end CKLaneG3.S.C0.B13


