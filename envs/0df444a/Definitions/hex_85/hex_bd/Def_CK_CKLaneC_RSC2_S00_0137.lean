-- Prove2me | Definitions.hex_85.hex_bd.Def_CK_CKLaneC_RSC2_S00_0137
-- name    : CK_CKLaneC_RSC2_S00_0137
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T21:45:58.202212+00:00
-- url     : https://prove2.me/theorems/85bdb854-50bb-4aaa-9c58-faeb481ee6d2
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.S00_0137` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.S00_0137` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.S00_0137` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.S00_0137 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/S00_0137.lean)

import Definitions.hex_67.hex_e6.Def_CK_CKLaneC_RSC2_S00_0137_q00

namespace CKLaneC.RSC2.S00_0137
open CKLaneC.TM3 CKLaneC.RSCell
theorem region : RegionPosI 985162418487296 1125899906842624 13835058055282163712 18446744073709551616 12682136550675316736 13835058055282163712 :=
  (RegionPosI.split_b 1055531162664960 (RegionPosI.split_s 13258597302978740224 (RegionPosI.split_b 1020346790576128 (RegionPosI.of_check c0 q0 ok_0 985162418487296 1020346790576128 13835058055282163712 18446744073709551616 12682136550675316736 13258597302978740224 (by decide +kernel)) (RegionPosI.of_check c1 q1 ok_1 1020346790576128 1055531162664960 13835058055282163712 18446744073709551616 12682136550675316736 13258597302978740224 (by decide +kernel))) (RegionPosI.split_b 1020346790576128 (RegionPosI.of_check c2 q2 ok_2 985162418487296 1020346790576128 13835058055282163712 18446744073709551616 13258597302978740224 13835058055282163712 (by decide +kernel)) (RegionPosI.of_check c3 q3 ok_3 1020346790576128 1055531162664960 13835058055282163712 18446744073709551616 13258597302978740224 13835058055282163712 (by decide +kernel)))) (RegionPosI.split_s 13258597302978740224 (RegionPosI.split_b 1090715534753792 (RegionPosI.of_check c4 q4 ok_4 1055531162664960 1090715534753792 13835058055282163712 18446744073709551616 12682136550675316736 13258597302978740224 (by decide +kernel)) (RegionPosI.of_check c5 q5 ok_5 1090715534753792 1125899906842624 13835058055282163712 18446744073709551616 12682136550675316736 13258597302978740224 (by decide +kernel))) (RegionPosI.split_b 1090715534753792 (RegionPosI.of_check c6 q6 ok_6 1055531162664960 1090715534753792 13835058055282163712 18446744073709551616 13258597302978740224 13835058055282163712 (by decide +kernel)) (RegionPosI.of_check c7 q7 ok_7 1090715534753792 1125899906842624 13835058055282163712 18446744073709551616 13258597302978740224 13835058055282163712 (by decide +kernel)))))

end CKLaneC.RSC2.S00_0137


