-- Prove2me | Definitions.hex_75.hex_67.Def_CK_CKLaneM06_CapXHAgg_q00_q01_q01_q01
-- name    : CK_CKLaneM06_CapXHAgg_q00_q01_q01_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T20:46:03.145752+00:00
-- url     : https://prove2.me/theorems/7567daf2-b250-4224-a3a5-e9d026750a7a
-- title:
--   Courtade–Kumar proof module `CKLaneM06.CapXHAgg (piece 1 of 4) (piece 2 of 4) (piece 2 of 4) (piece 2 of 3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM06.CapXHAgg (piece 1 of 4) (piece 2 of 4) (piece 2 of 4) (piece 2 of 3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM06.CapXHAgg (piece 1 of 4) (piece 2 of 4) (piece 2 of 4) (piece 2 of 3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM06.CapXHAgg (piece 1 of 4) (piece 2 of 4) (piece 2 of 4) (piece 2 of 3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM06/CapXHAgg (piece 1 of 4) (piece 2 of 4) (piece 2 of 4) (piece 2 of 3).lean)

import Definitions.hex_6c.hex_36.Def_CK_CKLaneM06_CapXHAgg_q00_q01_q01_q01_q00

set_option autoImplicit false
namespace CKLaneM06.Cap.CapXHAgg
open GeneralCK CKLaneM06.Cap
theorem n_0202121212 : CapOn (cpathBox xhRoot [0, 2, 0, 2, 1, 2, 1, 2, 1, 2]) (3 / 40) :=
  CapOn.merge_path (p := [0, 2, 0, 2, 1, 2, 1, 2, 1, 2]) (ax := 0) (by decide) CapXHB.B006.cap_1 CapXHB.B006.cap_2

end CKLaneM06.Cap.CapXHAgg


