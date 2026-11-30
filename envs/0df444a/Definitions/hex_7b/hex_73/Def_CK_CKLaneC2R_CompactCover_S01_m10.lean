-- Prove2me | Definitions.hex_7b.hex_73.Def_CK_CKLaneC2R_CompactCover_S01_m10
-- name    : CK_CKLaneC2R_CompactCover_S01_m10
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T20:55:38.125367+00:00
-- url     : https://prove2.me/theorems/7b736ac5-dcb4-4ff0-8265-5ba04dd0b1cb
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

import Definitions.hex_1f.hex_9b.Def_CK_CKLaneC2R_CompactCover_S01_g78
import Definitions.hex_3c.hex_f7.Def_CK_CKLaneC2R_CompactCover_S01_g79
import Definitions.hex_46.hex_f8.Def_CK_CKLaneC2R_CompactCover_S01_g80
import Definitions.hex_2e.hex_6e.Def_CK_CKLaneC2R_CompactCover_S01_g81
import Definitions.hex_8d.hex_00.Def_CK_CKLaneC2R_CompactCover_S01_g82
import Definitions.hex_99.hex_a3.Def_CK_CKLaneC2R_CompactCover_S01_g83

namespace CKLaneC2R.CompactCover

theorem strip1_m10 {a z : ℝ} (ha1 : ((1/5 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((3/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((1/4 : ℚ) : ℝ))) (h746 : ¬ (a ≤ ((11/40 : ℚ) : ℝ))) (h998 : ¬ (a ≤ ((23/80 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h1106 : z ≤ ((217/400 : ℚ) : ℝ)
  · -- left
    by_cases h1107 : a ≤ ((47/160 : ℚ) : ℝ)
    · -- left
      by_cases h1108 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        by_cases h1109 : z ≤ ((1601/8000 : ℚ) : ℝ)
        · -- left
          exact strip1_s114 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1107 h1108 h1109
        · -- right
          exact strip1_s115 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1107 h1108 h1109
      · -- right
        exact strip1_s116 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1107 h1108
    · -- right
      by_cases h1132 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        by_cases h1133 : z ≤ ((1601/8000 : ℚ) : ℝ)
        · -- left
          exact strip1_s117 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1107 h1132 h1133
        · -- right
          exact strip1_s118 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1107 h1132 h1133
      · -- right
        exact strip1_s119 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1107 h1132
  · -- right
    by_cases h1156 : z ≤ ((3083/4000 : ℚ) : ℝ)
    · -- left
      exact strip1_s120 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1156
    · -- right
      by_cases h1172 : z ≤ ((7079/8000 : ℚ) : ℝ)
      · -- left
        exact strip1_s121 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1156 h1172
      · -- right
        by_cases h1180 : z ≤ ((15071/16000 : ℚ) : ℝ)
        · -- left
          exact strip1_s122 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1156 h1172 h1180
        · -- right
          exact strip1_s123 ha1 ha2 hz1 hz2 h0 h746 h998 h1106 h1156 h1172 h1180

end CKLaneC2R.CompactCover


