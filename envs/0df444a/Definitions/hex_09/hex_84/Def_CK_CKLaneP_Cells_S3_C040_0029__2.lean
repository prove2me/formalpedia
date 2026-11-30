-- Prove2me | Definitions.hex_09.hex_84.Def_CK_CKLaneP_Cells_S3_C040_0029__2
-- name    : CK_CKLaneP_Cells_S3_C040_0029__2
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T00:01:14.744996+00:00
-- url     : https://prove2.me/theorems/09846334-04b2-4e2a-b2db-6db1af9121da
-- title:
--   Courtade–Kumar proof module `CKLaneP.Cells.S3.C040_0029 (+1 modules: CKLaneP.Cells.S3.C040_0030)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneP.Cells.S3.C040_0029 (+1 modules: CKLaneP.Cells.S3.C040_0030)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneP.Cells.S3.C040_0029 (+1 modules: CKLaneP.Cells.S3.C040_0030)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneP.Cells.S3.C040_0029 (+1 modules: CKLaneP.Cells.S3.C040_0030) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneP/Cells/S3/C040_0029 (+1 modules: CKLaneP/Cells/S3/C040_0030).lean)

import Definitions.hex_fd.hex_f7.Def_CK_CKLaneP_Cells_S3_C040_0029__2_q100

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneP.Cells.S3.C040_0030
open CKLaneP
theorem check : STree.check (1 / 200000 : ℚ) tree (2137 / 50000000 : ℚ) (4393 / 100000000 : ℚ) (1 : ℚ) (2 : ℚ) = true := by
  decide +kernel

end CKLaneP.Cells.S3.C040_0030


