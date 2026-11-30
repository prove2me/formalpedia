-- Prove2me | Definitions.hex_47.hex_42.Def_CK_CKLaneC2R_CompactCover_S05_g36
-- name    : CK_CKLaneC2R_CompactCover_S05_g36
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T09:22:42.226645+00:00
-- url     : https://prove2.me/theorems/4742a33a-a2ca-4c12-9feb-51b33488468e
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

import Definitions.hex_79.hex_7d.Def_CK_CKLaneC2R_Cells_S05_B012
import Definitions.hex_44.hex_43.Def_CK_CKLaneC2R_Cells_S05_B016
import Definitions.hex_c0.hex_7e.Def_CK_CKLaneC2R_Cells_S05_B017
import Definitions.hex_1d.hex_bd.Def_CK_CKLaneC2R_Cells_S05_B020

namespace CKLaneC2R.CompactCover

theorem strip5_s066 {a z : ℝ} (ha1 : ((9/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((1899/2000 : ℚ) : ℝ))) (h147 : ¬ (a ≤ ((3897/4000 : ℚ) : ℝ))) (h271 : ¬ (a ≤ ((7893/8000 : ℚ) : ℝ))) (h376 : a ≤ ((3177/3200 : ℚ) : ℝ)) (h377 : ¬ (a ≤ ((31671/32000 : ℚ) : ℝ))) (h416 : ¬ (a ≤ ((63441/64000 : ℚ) : ℝ))) (h444 : ¬ (z ≤ ((217/400 : ℚ) : ℝ))) (h449 : ¬ (z ≤ ((3083/4000 : ℚ) : ℝ))) (h452 : z ≤ ((7079/8000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h453 : z ≤ ((2649/3200 : ℚ) : ℝ)
  · -- left
    exact CKLaneC2R.Cells.S05.B012.c242_pos (not_le.mp h416).le h376 (not_le.mp h449).le h453
  · -- right
    by_cases h454 : z ≤ ((27403/32000 : ℚ) : ℝ)
    · -- left
      exact CKLaneC2R.Cells.S05.B016.c321_pos (not_le.mp h416).le h376 (not_le.mp h453).le h454
    · -- right
      exact CKLaneC2R.Cells.S05.B016.c323_pos (not_le.mp h416).le h376 (not_le.mp h454).le h452

theorem strip5_s067 {a z : ℝ} (ha1 : ((9/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((1899/2000 : ℚ) : ℝ))) (h147 : ¬ (a ≤ ((3897/4000 : ℚ) : ℝ))) (h271 : ¬ (a ≤ ((7893/8000 : ℚ) : ℝ))) (h376 : a ≤ ((3177/3200 : ℚ) : ℝ)) (h377 : ¬ (a ≤ ((31671/32000 : ℚ) : ℝ))) (h416 : ¬ (a ≤ ((63441/64000 : ℚ) : ℝ))) (h444 : ¬ (z ≤ ((217/400 : ℚ) : ℝ))) (h449 : ¬ (z ≤ ((3083/4000 : ℚ) : ℝ))) (h452 : ¬ (z ≤ ((7079/8000 : ℚ) : ℝ))) (h455 : z ≤ ((15071/16000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h456 : z ≤ ((29229/32000 : ℚ) : ℝ)
  · -- left
    exact CKLaneC2R.Cells.S05.B017.c352_pos (not_le.mp h416).le h376 (not_le.mp h452).le h456
  · -- right
    by_cases h457 : z ≤ ((59371/64000 : ℚ) : ℝ)
    · -- left
      exact CKLaneC2R.Cells.S05.B020.c410_pos (not_le.mp h416).le h376 (not_le.mp h456).le h457
    · -- right
      exact CKLaneC2R.Cells.S05.B020.c412_pos (not_le.mp h416).le h376 (not_le.mp h457).le h455

end CKLaneC2R.CompactCover


