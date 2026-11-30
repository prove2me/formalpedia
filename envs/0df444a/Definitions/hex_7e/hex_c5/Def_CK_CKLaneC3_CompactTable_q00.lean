-- Prove2me | Definitions.hex_7e.hex_c5.Def_CK_CKLaneC3_CompactTable_q00
-- name    : CK_CKLaneC3_CompactTable_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T20:25:22.733971+00:00
-- url     : https://prove2.me/theorems/7ec5d818-7c86-49c5-971a-df542ad89603
-- title:
--   Courtade–Kumar proof module `CKLaneC3.CompactTable (piece 1 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC3.CompactTable (piece 1 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC3.CompactTable (piece 1 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC3.CompactTable (piece 1 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC3/CompactTable (piece 1 of 3).lean)

import Definitions.hex_c4.hex_ab.Def_CK_CKLaneC3_CompactChunk00
import Definitions.hex_64.hex_9d.Def_CK_CKLaneC3_CompactChunk01
import Definitions.hex_79.hex_39.Def_CK_CKLaneC3_CompactChunk02
import Definitions.hex_5e.hex_30.Def_CK_CKLaneC3_CompactChunk03
import Definitions.hex_ee.hex_d8.Def_CK_CKLaneC3_CompactChunk04
import Definitions.hex_13.hex_44.Def_CK_CKLaneC3_CompactChunk05
import Definitions.hex_45.hex_cc.Def_CK_CKLaneC3_CompactChunk06
import Definitions.hex_4d.hex_23.Def_CK_CKLaneC3_CompactChunk07
import Definitions.hex_ac.hex_57.Def_CK_CKLaneC3_CompactChunk08
import Definitions.hex_67.hex_2a.Def_CK_CKLaneC3_CompactChunk09
import Definitions.hex_c0.hex_62.Def_CK_CKLaneC3_CompactChunk10
import Definitions.hex_6b.hex_82.Def_CK_CKLaneC3_CompactChunk11
import Definitions.hex_4f.hex_b0.Def_CK_CKLaneC3_CompactChunk12
import Definitions.hex_89.hex_94.Def_CK_CKLaneC3_CompactChunk13
import Definitions.hex_ec.hex_30.Def_CK_CKLaneC3_CompactChunk14
import Definitions.hex_4d.hex_0c.Def_CK_CKLaneC3_CompactChunk15
import Definitions.hex_65.hex_c6.Def_CK_CKLaneC3_CompactChunk16
import Definitions.hex_ec.hex_6f.Def_CK_CKLaneC3_CompactChunk17
import Definitions.hex_70.hex_12.Def_CK_CKLaneC3_CompactChunk18
import Definitions.hex_c0.hex_82.Def_CK_CKLaneC3_CompactChunk19
import Definitions.hex_e2.hex_e1.Def_CK_CKLaneC3_CompactChunk20
import Definitions.hex_5f.hex_08.Def_CK_CKLaneC3_CompactChunk21
import Definitions.hex_3d.hex_d5.Def_CK_CKLaneC3_CompactChunk22
import Definitions.hex_93.hex_9e.Def_CK_CKLaneC3_CompactChunk23
import Definitions.hex_cc.hex_42.Def_CK_CKLaneC3_CompactChunk24
import Definitions.hex_16.hex_93.Def_CK_CKLaneC3_CompactChunk25
import Definitions.hex_e3.hex_f3.Def_CK_CKLaneC3_CompactChunk26
import Definitions.hex_ed.hex_59.Def_CK_CKLaneC3_CompactChunk27
import Definitions.hex_de.hex_64.Def_CK_CKLaneC3_CompactChunk28
import Definitions.hex_b0.hex_0a.Def_CK_CKLaneC3_CompactChunk29
import Definitions.hex_57.hex_df.Def_CK_CKLaneC3_CompactChunk30
import Definitions.hex_83.hex_d8.Def_CK_CKLaneC3_CompactChunk31
import Definitions.hex_78.hex_6f.Def_CK_CKLaneC3_CompactChunk32
import Definitions.hex_ef.hex_a1.Def_CK_CKLaneC3_CompactChunk33
import Definitions.hex_4f.hex_4d.Def_CK_CKLaneC3_CompactChunk34
import Definitions.hex_a6.hex_be.Def_CK_CKLaneC3_CompactChunk35
import Definitions.hex_4d.hex_5a.Def_CK_CKLaneC3_CompactChunk36
import Definitions.hex_f2.hex_6b.Def_CK_CKLaneC3_CompactChunk37
import Definitions.hex_d1.hex_42.Def_CK_CKLaneC3_CompactChunk38
import Definitions.hex_85.hex_0f.Def_CK_CKLaneC3_CompactChunk39



/-! Lane C3 compact slope table (generated). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace CKLaneC3.CompactTable
open CKLaneC3.SlopeTable CKLaneC3.SlopeChain
open CKLaneC3

def T : List (List Piece) := [CompactChunk00.chunk, CompactChunk01.chunk, CompactChunk02.chunk, CompactChunk03.chunk, CompactChunk04.chunk, CompactChunk05.chunk, CompactChunk06.chunk, CompactChunk07.chunk, CompactChunk08.chunk, CompactChunk09.chunk, CompactChunk10.chunk, CompactChunk11.chunk, CompactChunk12.chunk, CompactChunk13.chunk, CompactChunk14.chunk, CompactChunk15.chunk, CompactChunk16.chunk, CompactChunk17.chunk, CompactChunk18.chunk, CompactChunk19.chunk, CompactChunk20.chunk, CompactChunk21.chunk, CompactChunk22.chunk, CompactChunk23.chunk, CompactChunk24.chunk, CompactChunk25.chunk, CompactChunk26.chunk, CompactChunk27.chunk, CompactChunk28.chunk, CompactChunk29.chunk, CompactChunk30.chunk, CompactChunk31.chunk, CompactChunk32.chunk, CompactChunk33.chunk, CompactChunk34.chunk, CompactChunk35.chunk, CompactChunk36.chunk, CompactChunk37.chunk, CompactChunk38.chunk, CompactChunk39.chunk]

end CKLaneC3.CompactTable


