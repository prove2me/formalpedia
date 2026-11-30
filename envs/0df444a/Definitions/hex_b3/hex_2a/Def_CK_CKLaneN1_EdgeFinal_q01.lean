-- Prove2me | Definitions.hex_b3.hex_2a.Def_CK_CKLaneN1_EdgeFinal_q01
-- name    : CK_CKLaneN1_EdgeFinal_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T17:27:02.526173+00:00
-- url     : https://prove2.me/theorems/b32a225d-ff45-460e-b4f0-8748d2f406ec
-- title:
--   Courtade–Kumar proof module `CKLaneN1.EdgeFinal (piece 2 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN1.EdgeFinal (piece 2 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN1.EdgeFinal (piece 2 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN1.EdgeFinal (piece 2 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN1/EdgeFinal (piece 2 of 4).lean)

import Definitions.hex_d2.hex_09.Def_CK_CKLaneN1_EdgeFinal_q00

set_option autoImplicit false
namespace CKLaneN1.Edge
open GeneralCK SmallMeanPhiCutoff
/-- Every leftEdge leaf passes the kernel check. -/
theorem edgeTree_ok : edgeTree.allLeaves (fun p w => edgeLeafOK (edgeRoot.ofPath p) w) = true := by
  unfold PT.allLeaves
  apply all_of_chunks (fun q => edgeLeafOK (edgeRoot.ofPath q.1) q.2) 50 61 edgeTree.leaves
    (by rw [edgeTree_length]; decide)
  intro k hk
  interval_cases k
  · exact EdgeShard.E00
  · exact EdgeShard.E01
  · exact EdgeShard.E02
  · exact EdgeShard.E03
  · exact EdgeShard.E04
  · exact EdgeShard.E05
  · exact EdgeShard.E06
  · exact EdgeShard.E07
  · exact EdgeShard.E08
  · exact EdgeShard.E09
  · exact EdgeShard.E10
  · exact EdgeShard.E11
  · exact EdgeShard.E12
  · exact EdgeShard.E13
  · exact EdgeShard.E14
  · exact EdgeShard.E15
  · exact EdgeShard.E16
  · exact EdgeShard.E17
  · exact EdgeShard.E18
  · exact EdgeShard.E19
  · exact EdgeShard.E20
  · exact EdgeShard.E21
  · exact EdgeShard.E22
  · exact EdgeShard.E23
  · exact EdgeShard.E24
  · exact EdgeShard.E25
  · exact EdgeShard.E26
  · exact EdgeShard.E27
  · exact EdgeShard.E28
  · exact EdgeShard.E29
  · exact EdgeShard.E30
  · exact EdgeShard.E31
  · exact EdgeShard.E32
  · exact EdgeShard.E33
  · exact EdgeShard.E34
  · exact EdgeShard.E35
  · exact EdgeShard.E36
  · exact EdgeShard.E37
  · exact EdgeShard.E38
  · exact EdgeShard.E39
  · exact EdgeShard.E40
  · exact EdgeShard.E41
  · exact EdgeShard.E42
  · exact EdgeShard.E43
  · exact EdgeShard.E44
  · exact EdgeShard.E45
  · exact EdgeShard.E46
  · exact EdgeShard.E47
  · exact EdgeShard.E48
  · exact EdgeShard.E49
  · exact EdgeShard.E50
  · exact EdgeShard.E51
  · exact EdgeShard.E52
  · exact EdgeShard.E53
  · exact EdgeShard.E54
  · exact EdgeShard.E55
  · exact EdgeShard.E56
  · exact EdgeShard.E57
  · exact EdgeShard.E58
  · exact EdgeShard.E59
  · exact EdgeShard.E60

end CKLaneN1.Edge


