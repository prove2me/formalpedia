-- Prove2me | Definitions.hex_6a.hex_67.Def_CK_CKLaneC2R_CompactCover_S01_m00
-- name    : CK_CKLaneC2R_CompactCover_S01_m00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T19:09:40.62543+00:00
-- url     : https://prove2.me/theorems/6a674184-e9c4-4a3c-b37e-0fbcf245f518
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

import Definitions.hex_87.hex_8f.Def_CK_CKLaneC2R_CompactCover_S01_g00
import Definitions.hex_ce.hex_3d.Def_CK_CKLaneC2R_CompactCover_S01_g01
import Definitions.hex_45.hex_15.Def_CK_CKLaneC2R_CompactCover_S01_g02
import Definitions.hex_40.hex_8a.Def_CK_CKLaneC2R_CompactCover_S01_g03
import Definitions.hex_65.hex_92.Def_CK_CKLaneC2R_CompactCover_S01_g04
import Definitions.hex_42.hex_66.Def_CK_CKLaneC2R_CompactCover_S01_g05
import Definitions.hex_51.hex_57.Def_CK_CKLaneC2R_CompactCover_S01_g06
import Definitions.hex_d7.hex_46.Def_CK_CKLaneC2R_CompactCover_S01_g07
import Definitions.hex_c4.hex_3f.Def_CK_CKLaneC2R_CompactCover_S01_g08
import Definitions.hex_3b.hex_31.Def_CK_CKLaneC2R_CompactCover_S01_g09

namespace CKLaneC2R.CompactCover

theorem strip1_m00 {a z : ℝ} (ha1 : ((1/5 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((3/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((1/4 : ℚ) : ℝ)) (h1 : a ≤ ((9/40 : ℚ) : ℝ)) (h2 : a ≤ ((17/80 : ℚ) : ℝ)) (h3 : a ≤ ((33/160 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h4 : z ≤ ((217/400 : ℚ) : ℝ)
  · -- left
    by_cases h5 : a ≤ ((13/64 : ℚ) : ℝ)
    · -- left
      by_cases h6 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        by_cases h7 : z ≤ ((1601/8000 : ℚ) : ℝ)
        · -- left
          exact strip1_s000 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h5 h6 h7
        · -- right
          exact strip1_s001 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h5 h6 h7
      · -- right
        exact strip1_s002 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h5 h6
    · -- right
      by_cases h36 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        by_cases h37 : z ≤ ((1601/8000 : ℚ) : ℝ)
        · -- left
          exact strip1_s003 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h5 h36 h37
        · -- right
          exact strip1_s004 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h5 h36 h37
      · -- right
        exact strip1_s005 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h5 h36
  · -- right
    by_cases h66 : z ≤ ((3083/4000 : ℚ) : ℝ)
    · -- left
      exact strip1_s006 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h66
    · -- right
      by_cases h82 : z ≤ ((7079/8000 : ℚ) : ℝ)
      · -- left
        exact strip1_s007 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h66 h82
      · -- right
        by_cases h92 : z ≤ ((15071/16000 : ℚ) : ℝ)
        · -- left
          exact strip1_s008 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h66 h82 h92
        · -- right
          by_cases h100 : z ≤ ((6211/6400 : ℚ) : ℝ)
          · -- left
            exact strip1_s009 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h66 h82 h92 h100
          · -- right
            exact strip1_s010 ha1 ha2 hz1 hz2 h0 h1 h2 h3 h4 h66 h82 h92 h100

end CKLaneC2R.CompactCover


