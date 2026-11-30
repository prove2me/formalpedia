-- Prove2me | Definitions.hex_70.hex_cc.Def_CK_CKLaneC2R_CompactCover_S05_g11
-- name    : CK_CKLaneC2R_CompactCover_S05_g11
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T00:40:58.47956+00:00
-- url     : https://prove2.me/theorems/70cc2956-860b-422e-90f5-3942beb38ad9
-- title:
--   Courtade–Kumar proof module `CKLaneC2R.CompactCover.S05 (proof part of strip5)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC2R.CompactCover.S05 (proof part of strip5)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC2R.CompactCover.S05 (proof part of strip5)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC2R.CompactCover.S05 (proof part of strip5) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC2R/CompactCover/S05 (proof part of strip5).lean)

import Definitions.hex_bd.hex_c7.Def_CK_CKLaneC2R_Cells_S05_B009
import Definitions.hex_79.hex_7d.Def_CK_CKLaneC2R_Cells_S05_B012
import Definitions.hex_ed.hex_f8.Def_CK_CKLaneC2R_Cells_S05_B013
import Definitions.hex_44.hex_43.Def_CK_CKLaneC2R_Cells_S05_B016
import Definitions.hex_c0.hex_7e.Def_CK_CKLaneC2R_Cells_S05_B017
import Definitions.hex_1d.hex_bd.Def_CK_CKLaneC2R_Cells_S05_B020
import Definitions.hex_60.hex_99.Def_CK_CKLaneC2R_Cells_S05_B023

namespace CKLaneC2R.CompactCover

theorem strip5_s017 {a z : ℝ} (ha1 : ((9/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((1899/2000 : ℚ) : ℝ)) (h1 : ¬ (a ≤ ((3699/4000 : ℚ) : ℝ))) (h69 : ¬ (a ≤ ((7497/8000 : ℚ) : ℝ))) (h107 : ¬ (z ≤ ((217/400 : ℚ) : ℝ))) (h116 : ¬ (z ≤ ((3083/4000 : ℚ) : ℝ))) (h121 : ¬ (z ≤ ((7079/8000 : ℚ) : ℝ))) (h126 : ¬ (a ≤ ((15093/16000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h137 : z ≤ ((15071/16000 : ℚ) : ℝ)
  · -- left
    by_cases h138 : z ≤ ((29229/32000 : ℚ) : ℝ)
    · -- left
      exact CKLaneC2R.Cells.S05.B009.c198_pos (not_le.mp h126).le h0 (not_le.mp h121).le h138
    · -- right
      by_cases h139 : z ≤ ((59371/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S05.B012.c250_pos (not_le.mp h126).le h0 (not_le.mp h138).le h139
      · -- right
        exact CKLaneC2R.Cells.S05.B012.c252_pos (not_le.mp h126).le h0 (not_le.mp h139).le h137
  · -- right
    by_cases h140 : z ≤ ((6211/6400 : ℚ) : ℝ)
    · -- left
      by_cases h141 : z ≤ ((61197/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S05.B013.c264_pos (not_le.mp h126).le h0 (not_le.mp h137).le h141
      · -- right
        exact CKLaneC2R.Cells.S05.B013.c266_pos (not_le.mp h126).le h0 (not_le.mp h141).le h140
    · -- right
      by_cases h142 : z ≤ ((63023/64000 : ℚ) : ℝ)
      · -- left
        by_cases h143 : z ≤ ((125133/128000 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S05.B016.c332_pos (not_le.mp h126).le h0 (not_le.mp h140).le h143
        · -- right
          exact CKLaneC2R.Cells.S05.B016.c333_pos (not_le.mp h126).le h0 (not_le.mp h143).le h142
      · -- right
        by_cases h144 : z ≤ ((126959/128000 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S05.B017.c342_pos (not_le.mp h126).le h0 (not_le.mp h142).le h144
        · -- right
          by_cases h145 : z ≤ ((254831/256000 : ℚ) : ℝ)
          · -- left
            exact CKLaneC2R.Cells.S05.B020.c408_pos (not_le.mp h126).le h0 (not_le.mp h144).le h145
          · -- right
            by_cases h146 : z ≤ ((20423/20480 : ℚ) : ℝ)
            · -- left
              exact CKLaneC2R.Cells.S05.B023.c475_pos (not_le.mp h126).le h0 (not_le.mp h145).le h146
            · -- right
              exact CKLaneC2R.Cells.S05.B023.c476_pos (not_le.mp h126).le h0 (not_le.mp h146).le hz2

end CKLaneC2R.CompactCover


