-- Prove2me | Definitions.hex_07.hex_c3.Def_CK_CKLaneC2R_CompactCover_S01_g73
-- name    : CK_CKLaneC2R_CompactCover_S01_g73
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T18:40:00.323925+00:00
-- url     : https://prove2.me/theorems/07c3f51e-88f3-47d9-9b8e-eea55ac9c972
-- title:
--   Courtade–Kumar proof module `CKLaneC2R.CompactCover.S01 (proof part of strip1)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC2R.CompactCover.S01 (proof part of strip1)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC2R.CompactCover.S01 (proof part of strip1)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC2R.CompactCover.S01 (proof part of strip1) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC2R/CompactCover/S01 (proof part of strip1).lean)

import Definitions.hex_25.hex_b4.Def_CK_CKLaneC2R_Cells_S01_B001
import Definitions.hex_c5.hex_19.Def_CK_CKLaneC2R_Cells_S01_B002
import Definitions.hex_79.hex_4b.Def_CK_CKLaneC2R_Cells_S01_B003

namespace CKLaneC2R.CompactCover

theorem strip1_s105 {a z : ℝ} (ha1 : ((1/5 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((3/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((1/4 : ℚ) : ℝ))) (h746 : ¬ (a ≤ ((11/40 : ℚ) : ℝ))) (h998 : a ≤ ((23/80 : ℚ) : ℝ)) (h999 : z ≤ ((217/400 : ℚ) : ℝ)) (h1000 : a ≤ ((9/32 : ℚ) : ℝ)) (h1001 : ¬ (z ≤ ((1257/4000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h1020 : z ≤ ((3427/8000 : ℚ) : ℝ)
  · -- left
    by_cases h1021 : z ≤ ((5941/16000 : ℚ) : ℝ)
    · -- left
      by_cases h1022 : z ≤ ((10969/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B001.c39_pos (not_le.mp h746).le h1000 (not_le.mp h1001).le h1022
      · -- right
        exact CKLaneC2R.Cells.S01.B002.c41_pos (not_le.mp h746).le h1000 (not_le.mp h1022).le h1021
    · -- right
      by_cases h1023 : z ≤ ((2559/6400 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B002.c43_pos (not_le.mp h746).le h1000 (not_le.mp h1021).le h1023
      · -- right
        exact CKLaneC2R.Cells.S01.B002.c45_pos (not_le.mp h746).le h1000 (not_le.mp h1023).le h1020
  · -- right
    by_cases h1024 : z ≤ ((7767/16000 : ℚ) : ℝ)
    · -- left
      by_cases h1025 : z ≤ ((14621/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B002.c55_pos (not_le.mp h746).le h1000 (not_le.mp h1020).le h1025
      · -- right
        exact CKLaneC2R.Cells.S01.B002.c56_pos (not_le.mp h746).le h1000 (not_le.mp h1025).le h1024
    · -- right
      by_cases h1026 : z ≤ ((16447/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B002.c59_pos (not_le.mp h746).le h1000 (not_le.mp h1024).le h1026
      · -- right
        exact CKLaneC2R.Cells.S01.B003.c60_pos (not_le.mp h746).le h1000 (not_le.mp h1026).le h999

end CKLaneC2R.CompactCover


