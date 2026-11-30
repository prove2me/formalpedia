-- Prove2me | Definitions.hex_79.hex_1d.Def_CK_CKLaneC2R_CompactCover_S00_g16
-- name    : CK_CKLaneC2R_CompactCover_S00_g16
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-03T10:56:32.750496+00:00
-- url     : https://prove2.me/theorems/791dd616-ef66-4741-963b-d75471b3efca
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

import Definitions.hex_a9.hex_f7.Def_CK_CKLaneC2R_Cells_S00_B040
import Definitions.hex_00.hex_6c.Def_CK_CKLaneC2R_Cells_S00_B041
import Definitions.hex_d8.hex_d7.Def_CK_CKLaneC2R_Cells_S00_B004
import Definitions.hex_91.hex_69.Def_CK_CKLaneC2R_Cells_S00_B005
import Definitions.hex_5b.hex_5d.Def_CK_CKLaneC2R_Cells_S00_B006

namespace CKLaneC2R.CompactCover

theorem strip0_s019 {a z : ℝ} (ha1 : ((3/20 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((1/5 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((7/40 : ℚ) : ℝ)) (h1 : a ≤ ((13/80 : ℚ) : ℝ)) (h2 : a ≤ ((5/32 : ℚ) : ℝ)) (h3 : ¬ (a ≤ ((49/320 : ℚ) : ℝ))) (h133 : z ≤ ((217/400 : ℚ) : ℝ)) (h134 : ¬ (z ≤ ((1257/4000 : ℚ) : ℝ))) (h184 : z ≤ ((3427/8000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h185 : z ≤ ((5941/16000 : ℚ) : ℝ)
  · -- left
    by_cases h186 : z ≤ ((10969/32000 : ℚ) : ℝ)
    · -- left
      by_cases h187 : a ≤ ((99/640 : ℚ) : ℝ)
      · -- left
        by_cases h188 : z ≤ ((841/2560 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S00.B040.c813_pos (not_le.mp h3).le h187 (not_le.mp h134).le h188
        · -- right
          exact CKLaneC2R.Cells.S00.B040.c815_pos (not_le.mp h3).le h187 (not_le.mp h188).le h186
      · -- right
        by_cases h189 : z ≤ ((841/2560 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S00.B040.c814_pos (not_le.mp h187).le h2 (not_le.mp h134).le h189
        · -- right
          exact CKLaneC2R.Cells.S00.B040.c816_pos (not_le.mp h187).le h2 (not_le.mp h189).le h186
    · -- right
      by_cases h190 : z ≤ ((22851/64000 : ℚ) : ℝ)
      · -- left
        by_cases h191 : a ≤ ((99/640 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S00.B041.c821_pos (not_le.mp h3).le h191 (not_le.mp h186).le h190
        · -- right
          exact CKLaneC2R.Cells.S00.B041.c822_pos (not_le.mp h191).le h2 (not_le.mp h186).le h190
      · -- right
        exact CKLaneC2R.Cells.S00.B004.c81_pos (not_le.mp h3).le h2 (not_le.mp h190).le h185
  · -- right
    by_cases h192 : z ≤ ((2559/6400 : ℚ) : ℝ)
    · -- left
      by_cases h193 : z ≤ ((24677/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B004.c89_pos (not_le.mp h3).le h2 (not_le.mp h185).le h193
      · -- right
        exact CKLaneC2R.Cells.S00.B004.c90_pos (not_le.mp h3).le h2 (not_le.mp h193).le h192
    · -- right
      by_cases h194 : z ≤ ((26503/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B004.c93_pos (not_le.mp h3).le h2 (not_le.mp h192).le h194
      · -- right
        exact CKLaneC2R.Cells.S00.B004.c94_pos (not_le.mp h3).le h2 (not_le.mp h194).le h184

theorem strip0_s020 {a z : ℝ} (ha1 : ((3/20 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((1/5 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((7/40 : ℚ) : ℝ)) (h1 : a ≤ ((13/80 : ℚ) : ℝ)) (h2 : a ≤ ((5/32 : ℚ) : ℝ)) (h3 : ¬ (a ≤ ((49/320 : ℚ) : ℝ))) (h133 : z ≤ ((217/400 : ℚ) : ℝ)) (h134 : ¬ (z ≤ ((1257/4000 : ℚ) : ℝ))) (h184 : ¬ (z ≤ ((3427/8000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h195 : z ≤ ((7767/16000 : ℚ) : ℝ)
  · -- left
    by_cases h196 : z ≤ ((14621/32000 : ℚ) : ℝ)
    · -- left
      by_cases h197 : z ≤ ((28329/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B005.c105_pos (not_le.mp h3).le h2 (not_le.mp h184).le h197
      · -- right
        exact CKLaneC2R.Cells.S00.B005.c106_pos (not_le.mp h3).le h2 (not_le.mp h197).le h196
    · -- right
      by_cases h198 : z ≤ ((6031/12800 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B005.c109_pos (not_le.mp h3).le h2 (not_le.mp h196).le h198
      · -- right
        exact CKLaneC2R.Cells.S00.B005.c110_pos (not_le.mp h3).le h2 (not_le.mp h198).le h195
  · -- right
    by_cases h199 : z ≤ ((16447/32000 : ℚ) : ℝ)
    · -- left
      by_cases h200 : z ≤ ((31981/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B006.c121_pos (not_le.mp h3).le h2 (not_le.mp h195).le h200
      · -- right
        exact CKLaneC2R.Cells.S00.B006.c122_pos (not_le.mp h3).le h2 (not_le.mp h200).le h199
    · -- right
      by_cases h201 : z ≤ ((33807/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B006.c125_pos (not_le.mp h3).le h2 (not_le.mp h199).le h201
      · -- right
        exact CKLaneC2R.Cells.S00.B006.c126_pos (not_le.mp h3).le h2 (not_le.mp h201).le h133

end CKLaneC2R.CompactCover


