-- Prove2me | Definitions.hex_5b.hex_f0.Def_CK_CKLaneC2R_CompactCover_S00_g54
-- name    : CK_CKLaneC2R_CompactCover_S00_g54
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-03T04:26:34.340996+00:00
-- url     : https://prove2.me/theorems/5bf0b778-1acf-4947-b8b9-840c5a1a7d59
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

import Definitions.hex_04.hex_25.Def_CK_CKLaneC2R_Cells_S00_B061
import Definitions.hex_0a.hex_4a.Def_CK_CKLaneC2R_Cells_S00_B034
import Definitions.hex_44.hex_b8.Def_CK_CKLaneC2R_Cells_S00_B035

namespace CKLaneC2R.CompactCover

theorem strip0_s065 {a z : ℝ} (ha1 : ((3/20 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((1/5 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((7/40 : ℚ) : ℝ)) (h1 : ¬ (a ≤ ((13/80 : ℚ) : ℝ))) (h481 : ¬ (a ≤ ((27/160 : ℚ) : ℝ))) (h693 : a ≤ ((11/64 : ℚ) : ℝ)) (h694 : z ≤ ((217/400 : ℚ) : ℝ)) (h695 : z ≤ ((1257/4000 : ℚ) : ℝ)) (h696 : z ≤ ((1601/8000 : ℚ) : ℝ)) (h697 : ¬ (z ≤ ((2289/16000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h713 : z ≤ ((5491/32000 : ℚ) : ℝ)
  · -- left
    by_cases h714 : z ≤ ((10069/64000 : ℚ) : ℝ)
    · -- left
      by_cases h715 : z ≤ ((769/5120 : ℚ) : ℝ)
      · -- left
        by_cases h716 : a ≤ ((109/640 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S00.B061.c1223_pos (not_le.mp h481).le h716 (not_le.mp h697).le h715
        · -- right
          exact CKLaneC2R.Cells.S00.B061.c1224_pos (not_le.mp h716).le h693 (not_le.mp h697).le h715
      · -- right
        exact CKLaneC2R.Cells.S00.B034.c694_pos (not_le.mp h481).le h693 (not_le.mp h715).le h714
    · -- right
      by_cases h717 : z ≤ ((21051/128000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B034.c697_pos (not_le.mp h481).le h693 (not_le.mp h714).le h717
      · -- right
        exact CKLaneC2R.Cells.S00.B034.c698_pos (not_le.mp h481).le h693 (not_le.mp h717).le h713
  · -- right
    by_cases h718 : a ≤ ((109/640 : ℚ) : ℝ)
    · -- left
      by_cases h719 : z ≤ ((2379/12800 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B035.c701_pos (not_le.mp h481).le h718 (not_le.mp h713).le h719
      · -- right
        exact CKLaneC2R.Cells.S00.B035.c703_pos (not_le.mp h481).le h718 (not_le.mp h719).le h696
    · -- right
      by_cases h720 : z ≤ ((2379/12800 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S00.B035.c702_pos (not_le.mp h718).le h693 (not_le.mp h713).le h720
      · -- right
        exact CKLaneC2R.Cells.S00.B035.c704_pos (not_le.mp h718).le h693 (not_le.mp h720).le h696

end CKLaneC2R.CompactCover


