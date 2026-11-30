-- Prove2me | Definitions.hex_97.hex_a7.Def_CK_CKLaneC_RSC2_BA_0192
-- name    : CK_CKLaneC_RSC2_BA_0192
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T11:18:36.629578+00:00
-- url     : https://prove2.me/theorems/97a750f8-4b98-44d6-9663-e588eb255d63
-- title:
--   Courtade–Kumar proof module `CKLaneC.RSC2.BA_0192` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC.RSC2.BA_0192` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC.RSC2.BA_0192` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC.RSC2.BA_0192 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC/RSC2/BA_0192.lean)

import Definitions.hex_bd.hex_31.Def_CK_CKLaneC_RSC2_BA_0192_q00

namespace CKLaneC.RSC2.BA_0192
open CKLaneC.TM3 CKLaneC.RSCell
theorem region : RegionPosI 3458764513820540928 4611686018427387904 13835058055282163712 18446744073709551616 14411518807585587200 16429131440647569408 :=
  (RegionPosI.split_b 4035225266123964416 (RegionPosI.split_t 16140901064495857664 (RegionPosI.split_s 15420325124116578304 (RegionPosI.of_check c0 q0 ok_0 3458764513820540928 4035225266123964416 13835058055282163712 16140901064495857664 14411518807585587200 15420325124116578304 (by decide +kernel)) (RegionPosI.of_check c1 q1 ok_1 3458764513820540928 4035225266123964416 13835058055282163712 16140901064495857664 15420325124116578304 16429131440647569408 (by decide +kernel))) (RegionPosI.split_s 15420325124116578304 (RegionPosI.of_check c2 q2 ok_2 3458764513820540928 4035225266123964416 16140901064495857664 18446744073709551616 14411518807585587200 15420325124116578304 (by decide +kernel)) (RegionPosI.of_check c3 q3 ok_3 3458764513820540928 4035225266123964416 16140901064495857664 18446744073709551616 15420325124116578304 16429131440647569408 (by decide +kernel)))) (RegionPosI.split_t 16140901064495857664 (RegionPosI.split_s 15420325124116578304 (RegionPosI.of_check c4 q4 ok_4 4035225266123964416 4611686018427387904 13835058055282163712 16140901064495857664 14411518807585587200 15420325124116578304 (by decide +kernel)) (RegionPosI.of_check c5 q5 ok_5 4035225266123964416 4611686018427387904 13835058055282163712 16140901064495857664 15420325124116578304 16429131440647569408 (by decide +kernel))) (RegionPosI.split_s 15420325124116578304 (RegionPosI.of_check c6 q6 ok_6 4035225266123964416 4611686018427387904 16140901064495857664 18446744073709551616 14411518807585587200 15420325124116578304 (by decide +kernel)) (RegionPosI.of_check c7 q7 ok_7 4035225266123964416 4611686018427387904 16140901064495857664 18446744073709551616 15420325124116578304 16429131440647569408 (by decide +kernel)))))

end CKLaneC.RSC2.BA_0192


