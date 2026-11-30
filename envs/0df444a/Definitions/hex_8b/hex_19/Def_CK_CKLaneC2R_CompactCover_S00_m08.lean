-- Prove2me | Definitions.hex_8b.hex_19.Def_CK_CKLaneC2R_CompactCover_S00_m08
-- name    : CK_CKLaneC2R_CompactCover_S00_m08
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T17:36:39.22833+00:00
-- url     : https://prove2.me/theorems/8b1925e7-51ee-4547-9b8e-67069fe7ca1b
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

import Definitions.hex_10.hex_9b.Def_CK_CKLaneC2R_CompactCover_S00_g68
import Definitions.hex_66.hex_f6.Def_CK_CKLaneC2R_CompactCover_S00_g69
import Definitions.hex_13.hex_f6.Def_CK_CKLaneC2R_CompactCover_S00_g70
import Definitions.hex_94.hex_1f.Def_CK_CKLaneC2R_CompactCover_S00_g71
import Definitions.hex_99.hex_2a.Def_CK_CKLaneC2R_CompactCover_S00_g72
import Definitions.hex_40.hex_eb.Def_CK_CKLaneC2R_CompactCover_S00_g73
import Definitions.hex_c3.hex_34.Def_CK_CKLaneC2R_CompactCover_S00_g74

namespace CKLaneC2R.CompactCover

theorem strip0_m08 {a z : ℝ} (ha1 : ((3/20 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((1/5 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((7/40 : ℚ) : ℝ))) (h891 : a ≤ ((3/16 : ℚ) : ℝ)) (h892 : a ≤ ((29/160 : ℚ) : ℝ)) (h893 : a ≤ ((57/320 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h894 : z ≤ ((217/400 : ℚ) : ℝ)
  · -- left
    by_cases h895 : z ≤ ((1257/4000 : ℚ) : ℝ)
    · -- left
      by_cases h896 : z ≤ ((1601/8000 : ℚ) : ℝ)
      · -- left
        by_cases h897 : z ≤ ((2289/16000 : ℚ) : ℝ)
        · -- left
          exact strip0_s082 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h895 h896 h897
        · -- right
          exact strip0_s083 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h895 h896 h897
      · -- right
        exact strip0_s084 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h895 h896
    · -- right
      exact strip0_s085 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h895
  · -- right
    by_cases h943 : z ≤ ((3083/4000 : ℚ) : ℝ)
    · -- left
      exact strip0_s086 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h943
    · -- right
      by_cases h959 : z ≤ ((7079/8000 : ℚ) : ℝ)
      · -- left
        exact strip0_s087 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h943 h959
      · -- right
        by_cases h967 : z ≤ ((15071/16000 : ℚ) : ℝ)
        · -- left
          exact strip0_s088 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h943 h959 h967
        · -- right
          by_cases h973 : z ≤ ((6211/6400 : ℚ) : ℝ)
          · -- left
            exact strip0_s089 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h943 h959 h967 h973
          · -- right
            exact strip0_s090 ha1 ha2 hz1 hz2 h0 h891 h892 h893 h894 h943 h959 h967 h973

end CKLaneC2R.CompactCover


