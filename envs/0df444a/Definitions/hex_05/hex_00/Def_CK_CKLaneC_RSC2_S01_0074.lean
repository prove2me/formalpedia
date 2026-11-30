-- Prove2me | Definitions.hex_05.hex_00.Def_CK_CKLaneC_RSC2_S01_0074
-- name    : CK_CKLaneC_RSC2_S01_0074
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T18:04:54.506374+00:00
-- url     : https://prove2.me/theorems/050036d4-7f3c-4b14-8869-b41eb8d654c1
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S01_0074` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S01_0074` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S01_0074` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S01_0074 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S01_0074.lean)

import Definitions.hex_65.hex_af.Def_CK_CKLaneC_RSC2_S01_0074_q00

namespace CKLaneC.RSC2.S01_0074
open CKLaneC.TM3 CKLaneC.RSCell
theorem region : RegionPosI 1688849860263936 1970324836974592 4611686018427387904 9223372036854775808 3458764513820540928 4035225266123964416 :=
  (RegionPosI.split_b 1829587348619264 (RegionPosI.split_s 3746994889972252672 (RegionPosI.split_b 1759218604441600 (RegionPosI.of_check c0 q0 ok_0 1688849860263936 1759218604441600 4611686018427387904 9223372036854775808 3458764513820540928 3746994889972252672 (by decide +kernel)) (RegionPosI.of_check c1 q1 ok_1 1759218604441600 1829587348619264 4611686018427387904 9223372036854775808 3458764513820540928 3746994889972252672 (by decide +kernel))) (RegionPosI.split_b 1759218604441600 (RegionPosI.of_check c2 q2 ok_2 1688849860263936 1759218604441600 4611686018427387904 9223372036854775808 3746994889972252672 4035225266123964416 (by decide +kernel)) (RegionPosI.of_check c3 q3 ok_3 1759218604441600 1829587348619264 4611686018427387904 9223372036854775808 3746994889972252672 4035225266123964416 (by decide +kernel)))) (RegionPosI.split_s 3746994889972252672 (RegionPosI.split_s 3602879701896396800 (RegionPosI.of_check c4 q4 ok_4 1829587348619264 1970324836974592 4611686018427387904 9223372036854775808 3458764513820540928 3602879701896396800 (by decide +kernel)) (RegionPosI.of_check c5 q5 ok_5 1829587348619264 1970324836974592 4611686018427387904 9223372036854775808 3602879701896396800 3746994889972252672 (by decide +kernel))) (RegionPosI.split_b 1899956092796928 (RegionPosI.of_check c6 q6 ok_6 1829587348619264 1899956092796928 4611686018427387904 9223372036854775808 3746994889972252672 4035225266123964416 (by decide +kernel)) (RegionPosI.of_check c7 q7 ok_7 1899956092796928 1970324836974592 4611686018427387904 9223372036854775808 3746994889972252672 4035225266123964416 (by decide +kernel)))))

end CKLaneC.RSC2.S01_0074


