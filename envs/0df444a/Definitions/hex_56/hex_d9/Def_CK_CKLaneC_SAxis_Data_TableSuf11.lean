-- Prove2me | Definitions.hex_56.hex_d9.Def_CK_CKLaneC_SAxis_Data_TableSuf11
-- name    : CK_CKLaneC_SAxis_Data_TableSuf11
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T08:27:29.108847+00:00
-- url     : https://prove2.me/theorems/56d9ad67-483d-4ce4-93ff-9f190ff92369
-- title:
--   Courtade–Kumar proof module `CKLaneC.SAxis.Data.Table (suffix chain 11)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.SAxis.Data.Table (suffix chain 11)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.SAxis.Data.Table (suffix chain 11)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.SAxis.Data.Table (suffix chain 11) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/SAxis/Data/Table (suffix chain 11).lean)

import Definitions.hex_c5.hex_87.Def_CK_CKLaneC_SAxis_Data_Tab11
import Definitions.hex_13.hex_98.Def_CK_CKLaneC_SAxis_Data_TableSuf12

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open CKLaneC.S3.SlopeTable CKLaneC.S3.SlopeChain
namespace CKLaneC.SAxis.Data
theorem tabsuf11_valid : TableValid [tab11, tab12, tab13] :=
  tableValid_cons tab11_valid tabsuf12_valid

end CKLaneC.SAxis.Data


