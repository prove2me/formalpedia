-- Prove2me | Definitions.hex_49.hex_d9.Def_CK_CKLaneC2R_CompactCover_S00_g10
-- name    : CK_CKLaneC2R_CompactCover_S00_g10
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-03T13:29:46.264465+00:00
-- url     : https://prove2.me/theorems/49d90573-76e7-494a-b4b9-087ee94a38e6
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

import Definitions.hex_e8.hex_a6.Def_CK_CKLaneC2R_Cells_S00_B068
import Definitions.hex_94.hex_5b.Def_CK_CKLaneC2R_Cells_S00_B069
import Definitions.hex_6f.hex_7d.Def_CK_CKLaneC2R_Cells_S00_B053
import Definitions.hex_e1.hex_f2.Def_CK_CKLaneC2R_Cells_S00_B054

namespace CKLaneC2R.CompactCover

theorem strip0_s013 {a z : ℝ} (ha1 : ((3/20 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((1/5 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((7/40 : ℚ) : ℝ)) (h1 : a ≤ ((13/80 : ℚ) : ℝ)) (h2 : a ≤ ((5/32 : ℚ) : ℝ)) (h3 : ¬ (a ≤ ((49/320 : ℚ) : ℝ))) (h133 : z ≤ ((217/400 : ℚ) : ℝ)) (h134 : z ≤ ((1257/4000 : ℚ) : ℝ)) (h135 : a ≤ ((99/640 : ℚ) : ℝ)) (h136 : z ≤ ((1601/8000 : ℚ) : ℝ)) (h137 : z ≤ ((2289/16000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h138 : z ≤ ((733/6400 : ℚ) : ℝ)
  · -- left
    by_cases h139 : z ≤ ((6417/64000 : ℚ) : ℝ)
    · -- left
      by_cases h140 : z ≤ ((11921/128000 : ℚ) : ℝ)
      · -- left
        by_cases h141 : z ≤ ((22929/256000 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S00.B068.c1378_pos (not_le.mp h3).le h135 hz1 h141
        · -- right
          exact CKLaneC2R.Cells.S00.B068.c1379_pos (not_le.mp h3).le h135 (not_le.mp h141).le h140
      · -- right
        by_cases h142 : z ≤ ((4951/51200 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S00.B069.c1382_pos (not_le.mp h3).le h135 (not_le.mp h140).le h142
        · -- right
          exact CKLaneC2R.Cells.S00.B069.c1383_pos (not_le.mp h3).le h135 (not_le.mp h142).le h139
    · -- right
      by_cases h143 : z ≤ ((13747/128000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B053.c1062_pos (not_le.mp h3).le h135 (not_le.mp h139).le h143
      · -- right
        exact CKLaneC2R.Cells.S00.B053.c1064_pos (not_le.mp h3).le h135 (not_le.mp h143).le h138
  · -- right
    by_cases h144 : z ≤ ((8243/64000 : ℚ) : ℝ)
    · -- left
      by_cases h145 : z ≤ ((15573/128000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B054.c1080_pos (not_le.mp h3).le h135 (not_le.mp h138).le h145
      · -- right
        exact CKLaneC2R.Cells.S00.B054.c1082_pos (not_le.mp h3).le h135 (not_le.mp h145).le h144
    · -- right
      by_cases h146 : z ≤ ((17399/128000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B054.c1088_pos (not_le.mp h3).le h135 (not_le.mp h144).le h146
      · -- right
        exact CKLaneC2R.Cells.S00.B054.c1090_pos (not_le.mp h3).le h135 (not_le.mp h146).le h137

end CKLaneC2R.CompactCover


