-- Prove2me | Definitions.hex_d7.hex_b1.Def_CK_CKLaneC2R_CompactCover_S02_m03
-- name    : CK_CKLaneC2R_CompactCover_S02_m03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T15:16:05.996546+00:00
-- url     : https://prove2.me/theorems/d7b18bdc-9722-40cd-9ce5-459c27c68e82
-- title:
--   Courtade–Kumar proof module `CKLaneC2R.CompactCover.S02 (proof part of strip2)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC2R.CompactCover.S02 (proof part of strip2)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC2R.CompactCover.S02 (proof part of strip2)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC2R.CompactCover.S02 (proof part of strip2) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC2R/CompactCover/S02 (proof part of strip2).lean)

import Definitions.hex_47.hex_2c.Def_CK_CKLaneC2R_CompactCover_S02_g18
import Definitions.hex_49.hex_2b.Def_CK_CKLaneC2R_CompactCover_S02_g19
import Definitions.hex_81.hex_62.Def_CK_CKLaneC2R_CompactCover_S02_g20
import Definitions.hex_77.hex_18.Def_CK_CKLaneC2R_CompactCover_S02_g21
import Definitions.hex_f6.hex_b1.Def_CK_CKLaneC2R_CompactCover_S02_g22
import Definitions.hex_ef.hex_d4.Def_CK_CKLaneC2R_CompactCover_S02_g23
import Definitions.hex_13.hex_ec.Def_CK_CKLaneC2R_CompactCover_S02_g24
import Definitions.hex_af.hex_7c.Def_CK_CKLaneC2R_CompactCover_S02_g25

namespace CKLaneC2R.CompactCover

theorem strip2_m03 {a z : ℝ} (ha1 : ((3/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((1/2 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((2/5 : ℚ) : ℝ)) (h1 : ¬ (a ≤ ((7/20 : ℚ) : ℝ))) (h315 : a ≤ ((3/8 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h316 : a ≤ ((29/80 : ℚ) : ℝ)
  · -- left
    by_cases h317 : z ≤ ((217/400 : ℚ) : ℝ)
    · -- left
      by_cases h318 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        by_cases h319 : a ≤ ((57/160 : ℚ) : ℝ)
        · -- left
          exact strip2_s028 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h317 h318 h319
        · -- right
          exact strip2_s029 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h317 h318 h319
      · -- right
        exact strip2_s030 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h317 h318
    · -- right
      by_cases h348 : z ≤ ((3083/4000 : ℚ) : ℝ)
      · -- left
        exact strip2_s031 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h317 h348
      · -- right
        by_cases h356 : z ≤ ((7079/8000 : ℚ) : ℝ)
        · -- left
          exact strip2_s032 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h317 h348 h356
        · -- right
          exact strip2_s033 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h317 h348 h356
  · -- right
    by_cases h375 : z ≤ ((217/400 : ℚ) : ℝ)
    · -- left
      by_cases h376 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        by_cases h377 : a ≤ ((59/160 : ℚ) : ℝ)
        · -- left
          exact strip2_s034 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h375 h376 h377
        · -- right
          exact strip2_s035 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h375 h376 h377
      · -- right
        exact strip2_s036 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h375 h376
    · -- right
      by_cases h405 : z ≤ ((3083/4000 : ℚ) : ℝ)
      · -- left
        exact strip2_s037 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h375 h405
      · -- right
        by_cases h413 : z ≤ ((7079/8000 : ℚ) : ℝ)
        · -- left
          exact strip2_s038 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h375 h405 h413
        · -- right
          exact strip2_s039 ha1 ha2 hz1 hz2 h0 h1 h315 h316 h375 h405 h413

end CKLaneC2R.CompactCover


