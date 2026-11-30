-- Prove2me | Definitions.hex_c2.hex_2c.Def_CK_CKLaneC2R_CompactCover_S03_g14
-- name    : CK_CKLaneC2R_CompactCover_S03_g14
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T04:57:52.891793+00:00
-- url     : https://prove2.me/theorems/c22c03e6-311a-4992-9eae-a37fa194dde4
-- title:
--   Courtade–Kumar proof module `CKLaneC2R.CompactCover.S03 (proof part of strip3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC2R.CompactCover.S03 (proof part of strip3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC2R.CompactCover.S03 (proof part of strip3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC2R.CompactCover.S03 (proof part of strip3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC2R/CompactCover/S03 (proof part of strip3).lean)

import Definitions.hex_43.hex_e3.Def_CK_CKLaneC2R_Cells_S03_B002
import Definitions.hex_c8.hex_44.Def_CK_CKLaneC2R_Cells_S03_B003
import Definitions.hex_94.hex_98.Def_CK_CKLaneC2R_Cells_S03_B005
import Definitions.hex_03.hex_dd.Def_CK_CKLaneC2R_Cells_S03_B006

namespace CKLaneC2R.CompactCover

theorem strip3_s020 {a z : ℝ} (ha1 : ((1/2 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((7/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((3/5 : ℚ) : ℝ))) (h220 : a ≤ ((13/20 : ℚ) : ℝ)) (h221 : a ≤ ((5/8 : ℚ) : ℝ)) (h222 : z ≤ ((217/400 : ℚ) : ℝ)) (h223 : ¬ (z ≤ ((1257/4000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h238 : a ≤ ((49/80 : ℚ) : ℝ)
  · -- left
    by_cases h239 : z ≤ ((3427/8000 : ℚ) : ℝ)
    · -- left
      by_cases h240 : z ≤ ((5941/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S03.B002.c51_pos (not_le.mp h0).le h238 (not_le.mp h223).le h240
      · -- right
        exact CKLaneC2R.Cells.S03.B002.c53_pos (not_le.mp h0).le h238 (not_le.mp h240).le h239
    · -- right
      by_cases h241 : z ≤ ((7767/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S03.B002.c59_pos (not_le.mp h0).le h238 (not_le.mp h239).le h241
      · -- right
        exact CKLaneC2R.Cells.S03.B003.c61_pos (not_le.mp h0).le h238 (not_le.mp h241).le h222
  · -- right
    by_cases h242 : z ≤ ((3427/8000 : ℚ) : ℝ)
    · -- left
      by_cases h243 : z ≤ ((5941/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S03.B002.c52_pos (not_le.mp h238).le h221 (not_le.mp h223).le h243
      · -- right
        exact CKLaneC2R.Cells.S03.B002.c54_pos (not_le.mp h238).le h221 (not_le.mp h243).le h242
    · -- right
      by_cases h244 : z ≤ ((7767/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S03.B003.c60_pos (not_le.mp h238).le h221 (not_le.mp h242).le h244
      · -- right
        exact CKLaneC2R.Cells.S03.B003.c62_pos (not_le.mp h238).le h221 (not_le.mp h244).le h222

theorem strip3_s021 {a z : ℝ} (ha1 : ((1/2 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((7/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((3/5 : ℚ) : ℝ))) (h220 : a ≤ ((13/20 : ℚ) : ℝ)) (h221 : a ≤ ((5/8 : ℚ) : ℝ)) (h222 : ¬ (z ≤ ((217/400 : ℚ) : ℝ))) (h245 : z ≤ ((3083/4000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h246 : a ≤ ((49/80 : ℚ) : ℝ)
  · -- left
    by_cases h247 : z ≤ ((5253/8000 : ℚ) : ℝ)
    · -- left
      by_cases h248 : z ≤ ((9593/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S03.B005.c115_pos (not_le.mp h0).le h246 (not_le.mp h222).le h248
      · -- right
        exact CKLaneC2R.Cells.S03.B005.c117_pos (not_le.mp h0).le h246 (not_le.mp h248).le h247
    · -- right
      by_cases h249 : z ≤ ((11419/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S03.B006.c123_pos (not_le.mp h0).le h246 (not_le.mp h247).le h249
      · -- right
        exact CKLaneC2R.Cells.S03.B006.c125_pos (not_le.mp h0).le h246 (not_le.mp h249).le h245
  · -- right
    by_cases h250 : z ≤ ((5253/8000 : ℚ) : ℝ)
    · -- left
      by_cases h251 : z ≤ ((9593/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S03.B005.c116_pos (not_le.mp h246).le h221 (not_le.mp h222).le h251
      · -- right
        exact CKLaneC2R.Cells.S03.B005.c118_pos (not_le.mp h246).le h221 (not_le.mp h251).le h250
    · -- right
      by_cases h252 : z ≤ ((11419/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S03.B006.c124_pos (not_le.mp h246).le h221 (not_le.mp h250).le h252
      · -- right
        exact CKLaneC2R.Cells.S03.B006.c126_pos (not_le.mp h246).le h221 (not_le.mp h252).le h245

end CKLaneC2R.CompactCover


