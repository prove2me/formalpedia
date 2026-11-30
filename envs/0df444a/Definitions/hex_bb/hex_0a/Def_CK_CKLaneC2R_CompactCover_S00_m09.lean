-- Prove2me | Definitions.hex_bb.hex_0a.Def_CK_CKLaneC2R_CompactCover_S00_m09
-- name    : CK_CKLaneC2R_CompactCover_S00_m09
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T16:09:10.818007+00:00
-- url     : https://prove2.me/theorems/bb0aa784-2d52-4796-b623-d7bb7a7c805f
-- title:
--   Courtade–Kumar proof module `CKLaneC2R.CompactCover.S00 (proof part of strip0)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC2R.CompactCover.S00 (proof part of strip0)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC2R.CompactCover.S00 (proof part of strip0)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC2R.CompactCover.S00 (proof part of strip0) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC2R/CompactCover/S00 (proof part of strip0).lean)

import Definitions.hex_9b.hex_46.Def_CK_CKLaneC2R_CompactCover_S00_g75
import Definitions.hex_20.hex_75.Def_CK_CKLaneC2R_CompactCover_S00_g76
import Definitions.hex_e3.hex_51.Def_CK_CKLaneC2R_CompactCover_S00_g77
import Definitions.hex_e0.hex_01.Def_CK_CKLaneC2R_CompactCover_S00_g78
import Definitions.hex_2e.hex_b2.Def_CK_CKLaneC2R_CompactCover_S00_g79
import Definitions.hex_c7.hex_e0.Def_CK_CKLaneC2R_CompactCover_S00_g80

namespace CKLaneC2R.CompactCover

theorem strip0_m09 {a z : ℝ} (ha1 : ((3/20 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((1/5 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((7/40 : ℚ) : ℝ))) (h891 : a ≤ ((3/16 : ℚ) : ℝ)) (h892 : a ≤ ((29/160 : ℚ) : ℝ)) (h893 : ¬ (a ≤ ((57/320 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h988 : z ≤ ((217/400 : ℚ) : ℝ)
  · -- left
    by_cases h989 : z ≤ ((1257/4000 : ℚ) : ℝ)
    · -- left
      by_cases h990 : z ≤ ((1601/8000 : ℚ) : ℝ)
      · -- left
        by_cases h991 : z ≤ ((2289/16000 : ℚ) : ℝ)
        · -- left
          exact strip0_s091 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h988 h989 h990 h991
        · -- right
          exact strip0_s092 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h988 h989 h990 h991
      · -- right
        exact strip0_s093 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h988 h989 h990
    · -- right
      exact strip0_s094 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h988 h989
  · -- right
    by_cases h1035 : z ≤ ((3083/4000 : ℚ) : ℝ)
    · -- left
      exact strip0_s095 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h988 h1035
    · -- right
      by_cases h1051 : z ≤ ((7079/8000 : ℚ) : ℝ)
      · -- left
        exact strip0_s096 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h988 h1035 h1051
      · -- right
        by_cases h1059 : z ≤ ((15071/16000 : ℚ) : ℝ)
        · -- left
          exact strip0_s097 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h988 h1035 h1051 h1059
        · -- right
          exact strip0_s098 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h988 h1035 h1051 h1059

end CKLaneC2R.CompactCover


