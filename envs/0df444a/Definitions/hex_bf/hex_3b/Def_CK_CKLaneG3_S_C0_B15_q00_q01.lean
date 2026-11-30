-- Prove2me | Definitions.hex_bf.hex_3b.Def_CK_CKLaneG3_S_C0_B15_q00_q01
-- name    : CK_CKLaneG3_S_C0_B15_q00_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T13:20:38.341126+00:00
-- url     : https://prove2.me/theorems/bf3b6b9c-d49c-40ed-a02b-fab15b1df7b9
-- title:
--   Courtade–Kumar proof module `CKLaneG3.S.C0.B15 (piece 1 of 4) (piece 2 of 5)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneG3.S.C0.B15 (piece 1 of 4) (piece 2 of 5)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneG3.S.C0.B15 (piece 1 of 4) (piece 2 of 5)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneG3.S.C0.B15 (piece 1 of 4) (piece 2 of 5) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneG3/S/C0/B15 (piece 1 of 4) (piece 2 of 5).lean)

import Definitions.hex_ad.hex_38.Def_CK_CKLaneG3_S_C0_B15_q00_q00

set_option autoImplicit false
set_option maxRecDepth 100000
namespace CKLaneG3.S.C0.B15
open CKLaneD CKLaneG3
theorem SH_ok : ∀ S ∈ SH, ∀ x ∈ S, SLeafOK (sBox (id x)) :=
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB062.paths CKLaneE.NLSB062.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB063.paths CKLaneE.NLSB063.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB106.paths CKLaneE.NLSB106.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB118.paths CKLaneE.NLSB118.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB119.paths CKLaneE.NLSB119.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB120.paths CKLaneE.NLSB120.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB121.paths CKLaneE.NLSB121.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB122.paths CKLaneE.NLSB122.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB123.paths CKLaneE.NLSB123.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB124.paths CKLaneE.NLSB124.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB125.paths CKLaneE.NLSB125.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB216.paths CKLaneE.NLSB216.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB218.paths CKLaneE.NLSB218.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB219.paths CKLaneE.NLSB219.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB220.paths CKLaneE.NLSB220.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB221.paths CKLaneE.NLSB221.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB222.paths CKLaneE.NLSB222.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB223.paths CKLaneE.NLSB223.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB224.paths CKLaneE.NLSB224.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB225.paths CKLaneE.NLSB225.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB226.paths CKLaneE.NLSB226.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB227.paths CKLaneE.NLSB227.family)
  (shards_cons (CKLaneE.SAdapt.family_sLeafOK CKLaneE.NLSB230.paths CKLaneE.NLSB230.family)
   shards_nil)))))))))))))))))))))))

end CKLaneG3.S.C0.B15


