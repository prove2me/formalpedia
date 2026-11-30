-- Prove2me | Definitions.hex_f4.hex_d4.Def_CK_CKLaneC2R_CompactCover_S05_g24
-- name    : CK_CKLaneC2R_CompactCover_S05_g24
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-03T17:02:40.907445+00:00
-- url     : https://prove2.me/theorems/f4d44e27-41e6-43b8-8880-21e171f49ec5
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
import Definitions.hex_20.hex_32.Def_CK_CKLaneC2R_Cells_S05_B011
import Definitions.hex_99.hex_dd.Def_CK_CKLaneC2R_Cells_S05_B014
import Definitions.hex_c0.hex_7e.Def_CK_CKLaneC2R_Cells_S05_B017

namespace CKLaneC2R.CompactCover

theorem strip5_s043 {a z : ℝ} (ha1 : ((9/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((1899/2000 : ℚ) : ℝ))) (h147 : ¬ (a ≤ ((3897/4000 : ℚ) : ℝ))) (h271 : a ≤ ((7893/8000 : ℚ) : ℝ)) (h272 : ¬ (a ≤ ((15687/16000 : ℚ) : ℝ))) (h316 : a ≤ ((31473/32000 : ℚ) : ℝ)) (h317 : ¬ (z ≤ ((217/400 : ℚ) : ℝ))) (h322 : ¬ (z ≤ ((3083/4000 : ℚ) : ℝ))) (h326 : z ≤ ((7079/8000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h327 : z ≤ ((2649/3200 : ℚ) : ℝ)
  · -- left
    exact CKLaneC2R.Cells.S05.B009.c184_pos (not_le.mp h272).le h316 (not_le.mp h322).le h327
  · -- right
    by_cases h328 : z ≤ ((27403/32000 : ℚ) : ℝ)
    · -- left
      exact CKLaneC2R.Cells.S05.B011.c233_pos (not_le.mp h272).le h316 (not_le.mp h327).le h328
    · -- right
      exact CKLaneC2R.Cells.S05.B011.c237_pos (not_le.mp h272).le h316 (not_le.mp h328).le h326

theorem strip5_s044 {a z : ℝ} (ha1 : ((9/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((1899/2000 : ℚ) : ℝ))) (h147 : ¬ (a ≤ ((3897/4000 : ℚ) : ℝ))) (h271 : a ≤ ((7893/8000 : ℚ) : ℝ)) (h272 : ¬ (a ≤ ((15687/16000 : ℚ) : ℝ))) (h316 : a ≤ ((31473/32000 : ℚ) : ℝ)) (h317 : ¬ (z ≤ ((217/400 : ℚ) : ℝ))) (h322 : ¬ (z ≤ ((3083/4000 : ℚ) : ℝ))) (h326 : ¬ (z ≤ ((7079/8000 : ℚ) : ℝ))) (h329 : z ≤ ((15071/16000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h330 : z ≤ ((29229/32000 : ℚ) : ℝ)
  · -- left
    exact CKLaneC2R.Cells.S05.B014.c287_pos (not_le.mp h272).le h316 (not_le.mp h326).le h330
  · -- right
    by_cases h331 : z ≤ ((59371/64000 : ℚ) : ℝ)
    · -- left
      exact CKLaneC2R.Cells.S05.B017.c345_pos (not_le.mp h272).le h316 (not_le.mp h330).le h331
    · -- right
      exact CKLaneC2R.Cells.S05.B017.c347_pos (not_le.mp h272).le h316 (not_le.mp h331).le h329

end CKLaneC2R.CompactCover


