-- Prove2me | Definitions.hex_24.hex_5d.Def_CK_CKLaneC2R_CompactCover_S05_g07
-- name    : CK_CKLaneC2R_CompactCover_S05_g07
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-03T06:47:24.370799+00:00
-- url     : https://prove2.me/theorems/245df137-9efd-4727-b6d3-8bdedd5da62e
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
import Definitions.hex_ed.hex_f8.Def_CK_CKLaneC2R_Cells_S05_B013
import Definitions.hex_44.hex_43.Def_CK_CKLaneC2R_Cells_S05_B016
import Definitions.hex_1d.hex_bd.Def_CK_CKLaneC2R_Cells_S05_B020
import Definitions.hex_60.hex_99.Def_CK_CKLaneC2R_Cells_S05_B023
import Definitions.hex_c0.hex_7e.Def_CK_CKLaneC2R_Cells_S05_B017

namespace CKLaneC2R.CompactCover

theorem strip5_s012 {a z : ℝ} (ha1 : ((9/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((1899/2000 : ℚ) : ℝ)) (h1 : ¬ (a ≤ ((3699/4000 : ℚ) : ℝ))) (h69 : a ≤ ((7497/8000 : ℚ) : ℝ)) (h70 : ¬ (z ≤ ((217/400 : ℚ) : ℝ))) (h79 : ¬ (z ≤ ((3083/4000 : ℚ) : ℝ))) (h84 : ¬ (z ≤ ((7079/8000 : ℚ) : ℝ))) (h89 : ¬ (z ≤ ((15071/16000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h94 : a ≤ ((2979/3200 : ℚ) : ℝ)
  · -- left
    by_cases h95 : z ≤ ((6211/6400 : ℚ) : ℝ)
    · -- left
      by_cases h96 : z ≤ ((61197/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S05.B012.c259_pos (not_le.mp h1).le h94 (not_le.mp h89).le h96
      · -- right
        exact CKLaneC2R.Cells.S05.B013.c261_pos (not_le.mp h1).le h94 (not_le.mp h96).le h95
    · -- right
      by_cases h97 : z ≤ ((63023/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S05.B013.c271_pos (not_le.mp h1).le h94 (not_le.mp h95).le h97
      · -- right
        by_cases h98 : z ≤ ((126959/128000 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S05.B016.c339_pos (not_le.mp h1).le h94 (not_le.mp h97).le h98
        · -- right
          by_cases h99 : z ≤ ((254831/256000 : ℚ) : ℝ)
          · -- left
            exact CKLaneC2R.Cells.S05.B020.c405_pos (not_le.mp h1).le h94 (not_le.mp h98).le h99
          · -- right
            by_cases h100 : z ≤ ((20423/20480 : ℚ) : ℝ)
            · -- left
              exact CKLaneC2R.Cells.S05.B023.c469_pos (not_le.mp h1).le h94 (not_le.mp h99).le h100
            · -- right
              exact CKLaneC2R.Cells.S05.B023.c470_pos (not_le.mp h1).le h94 (not_le.mp h100).le hz2
  · -- right
    by_cases h101 : z ≤ ((6211/6400 : ℚ) : ℝ)
    · -- left
      by_cases h102 : z ≤ ((61197/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S05.B013.c260_pos (not_le.mp h94).le h69 (not_le.mp h89).le h102
      · -- right
        exact CKLaneC2R.Cells.S05.B013.c262_pos (not_le.mp h94).le h69 (not_le.mp h102).le h101
    · -- right
      by_cases h103 : z ≤ ((63023/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S05.B013.c272_pos (not_le.mp h94).le h69 (not_le.mp h101).le h103
      · -- right
        by_cases h104 : z ≤ ((126959/128000 : ℚ) : ℝ)
        · -- left
          exact CKLaneC2R.Cells.S05.B017.c340_pos (not_le.mp h94).le h69 (not_le.mp h103).le h104
        · -- right
          by_cases h105 : z ≤ ((254831/256000 : ℚ) : ℝ)
          · -- left
            exact CKLaneC2R.Cells.S05.B020.c406_pos (not_le.mp h94).le h69 (not_le.mp h104).le h105
          · -- right
            by_cases h106 : z ≤ ((20423/20480 : ℚ) : ℝ)
            · -- left
              exact CKLaneC2R.Cells.S05.B023.c471_pos (not_le.mp h94).le h69 (not_le.mp h105).le h106
            · -- right
              exact CKLaneC2R.Cells.S05.B023.c472_pos (not_le.mp h94).le h69 (not_le.mp h106).le hz2

end CKLaneC2R.CompactCover


