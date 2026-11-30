-- Prove2me | Definitions.hex_5e.hex_2c.Def_CK_CKLaneM06_CapXHAgg_q00_q00_q02_q01_q00
-- name    : CK_CKLaneM06_CapXHAgg_q00_q00_q02_q01_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-06T14:38:10.486386+00:00
-- url     : https://prove2.me/theorems/5e2c71d7-a794-4a5c-be24-88375a931ec1
-- title:
--   Courtade–Kumar proof module `CKLaneM06.CapXHAgg (piece 1 of 4) (piece 1 of 4) (piece 3 of 4) (piece 2 of 3) (piece 1 of 2)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM06.CapXHAgg (piece 1 of 4) (piece 1 of 4) (piece 3 of 4) (piece 2 of 3) (piece 1 of 2)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM06.CapXHAgg (piece 1 of 4) (piece 1 of 4) (piece 3 of 4) (piece 2 of 3) (piece 1 of 2)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM06.CapXHAgg (piece 1 of 4) (piece 1 of 4) (piece 3 of 4) (piece 2 of 3) (piece 1 of 2) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM06/CapXHAgg (piece 1 of 4) (piece 1 of 4) (piece 3 of 4) (piece 2 of 3) (piece 1 of 2).lean)

import Definitions.hex_5d.hex_29.Def_CK_CKLaneM06_CapXHAgg_q00_q00_q02_q00


set_option autoImplicit false
namespace CKLaneM06.Cap.CapXHAgg
open GeneralCK CKLaneM06.Cap
theorem n_0202020212 : CapOn (cpathBox xhRoot [0, 2, 0, 2, 0, 2, 0, 2, 1, 2]) (3 / 40) :=
  CapOn.merge_path (p := [0, 2, 0, 2, 0, 2, 0, 2, 1, 2]) (ax := 0) (by decide) CapXH.C002.cap CapXH.C003.cap

end CKLaneM06.Cap.CapXHAgg


