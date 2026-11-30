-- Prove2me | Definitions.hex_dc.hex_69.Def_CK_CKLaneC2R_CompactCover_S05_g47
-- name    : CK_CKLaneC2R_CompactCover_S05_g47
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-03T10:15:27.618349+00:00
-- url     : https://prove2.me/theorems/dc69599d-e86b-47f2-bc23-1e4fb4218bae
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

import Definitions.hex_99.hex_dd.Def_CK_CKLaneC2R_Cells_S05_B014
import Definitions.hex_1d.hex_16.Def_CK_CKLaneC2R_Cells_S05_B010
import Definitions.hex_20.hex_32.Def_CK_CKLaneC2R_Cells_S05_B011
import Definitions.hex_28.hex_61.Def_CK_CKLaneC2R_Cells_S05_B015

namespace CKLaneC2R.CompactCover

theorem strip5_s085 {a z : ℝ} (ha1 : ((9/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((1899/2000 : ℚ) : ℝ))) (h147 : ¬ (a ≤ ((3897/4000 : ℚ) : ℝ))) (h271 : ¬ (a ≤ ((7893/8000 : ℚ) : ℝ))) (h376 : ¬ (a ≤ ((3177/3200 : ℚ) : ℝ))) (h473 : ¬ (a ≤ ((31869/32000 : ℚ) : ℝ))) (h550 : a ≤ ((63837/64000 : ℚ) : ℝ)) (h551 : a ≤ ((5103/5120 : ℚ) : ℝ)) (h552 : z ≤ ((217/400 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h553 : z ≤ ((1257/4000 : ℚ) : ℝ)
  · -- left
    by_cases h554 : z ≤ ((1601/8000 : ℚ) : ℝ)
    · -- left
      by_cases h555 : z ≤ ((2289/16000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S05.B014.c296_pos (not_le.mp h473).le h551 hz1 h555
      · -- right
        exact CKLaneC2R.Cells.S05.B014.c297_pos (not_le.mp h473).le h551 (not_le.mp h555).le h554
    · -- right
      exact CKLaneC2R.Cells.S05.B010.c213_pos (not_le.mp h473).le h551 (not_le.mp h554).le h553
  · -- right
    by_cases h556 : z ≤ ((3427/8000 : ℚ) : ℝ)
    · -- left
      exact CKLaneC2R.Cells.S05.B010.c217_pos (not_le.mp h473).le h551 (not_le.mp h553).le h556
    · -- right
      exact CKLaneC2R.Cells.S05.B010.c219_pos (not_le.mp h473).le h551 (not_le.mp h556).le h552

theorem strip5_s086 {a z : ℝ} (ha1 : ((9/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((1899/2000 : ℚ) : ℝ))) (h147 : ¬ (a ≤ ((3897/4000 : ℚ) : ℝ))) (h271 : ¬ (a ≤ ((7893/8000 : ℚ) : ℝ))) (h376 : ¬ (a ≤ ((3177/3200 : ℚ) : ℝ))) (h473 : ¬ (a ≤ ((31869/32000 : ℚ) : ℝ))) (h550 : a ≤ ((63837/64000 : ℚ) : ℝ)) (h551 : a ≤ ((5103/5120 : ℚ) : ℝ)) (h552 : ¬ (z ≤ ((217/400 : ℚ) : ℝ))) (h557 : z ≤ ((3083/4000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h558 : z ≤ ((5253/8000 : ℚ) : ℝ)
  · -- left
    exact CKLaneC2R.Cells.S05.B011.c231_pos (not_le.mp h473).le h551 (not_le.mp h552).le h558
  · -- right
    by_cases h559 : z ≤ ((11419/16000 : ℚ) : ℝ)
    · -- left
      exact CKLaneC2R.Cells.S05.B015.c309_pos (not_le.mp h473).le h551 (not_le.mp h558).le h559
    · -- right
      exact CKLaneC2R.Cells.S05.B015.c310_pos (not_le.mp h473).le h551 (not_le.mp h559).le h557

end CKLaneC2R.CompactCover


