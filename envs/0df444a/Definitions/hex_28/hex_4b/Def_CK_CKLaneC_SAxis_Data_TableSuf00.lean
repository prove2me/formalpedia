-- Prove2me | Definitions.hex_28.hex_4b.Def_CK_CKLaneC_SAxis_Data_TableSuf00
-- name    : CK_CKLaneC_SAxis_Data_TableSuf00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T15:36:29.48998+00:00
-- url     : https://prove2.me/theorems/284bce3e-ef9e-4eba-9642-cf6af944e347
-- title:
--   Courtade–Kumar proof module `CKLaneC.SAxis.Data.Table (suffix chain 00)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.SAxis.Data.Table (suffix chain 00)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.SAxis.Data.Table (suffix chain 00)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.SAxis.Data.Table (suffix chain 00) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/SAxis/Data/Table (suffix chain 00).lean)

import Definitions.hex_6e.hex_25.Def_CK_CKLaneC_SAxis_Data_Tab00
import Definitions.hex_46.hex_05.Def_CK_CKLaneC_SAxis_Data_TableSuf01

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open CKLaneC.S3.SlopeTable CKLaneC.S3.SlopeChain
namespace CKLaneC.SAxis.Data
theorem tabsuf00_valid : TableValid [tab00, tab01, tab02, tab03, tab04, tab05, tab06, tab07, tab08, tab09, tab10, tab11, tab12, tab13] :=
  tableValid_cons tab00_valid tabsuf01_valid

end CKLaneC.SAxis.Data


