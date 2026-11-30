-- Prove2me | Definitions.hex_14.hex_a0.Def_CK_CKLaneC2R_CompactCover_S01_m03
-- name    : CK_CKLaneC2R_CompactCover_S01_m03
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T15:29:14.227146+00:00
-- url     : https://prove2.me/theorems/14a00f13-cd49-479e-a6ea-15b7e9270be0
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

import Definitions.hex_20.hex_2e.Def_CK_CKLaneC2R_CompactCover_S01_g25
import Definitions.hex_0f.hex_84.Def_CK_CKLaneC2R_CompactCover_S01_g26
import Definitions.hex_d3.hex_56.Def_CK_CKLaneC2R_CompactCover_S01_g27
import Definitions.hex_c7.hex_61.Def_CK_CKLaneC2R_CompactCover_S01_g28
import Definitions.hex_6e.hex_fb.Def_CK_CKLaneC2R_CompactCover_S01_g29
import Definitions.hex_1e.hex_5c.Def_CK_CKLaneC2R_CompactCover_S01_g30
import Definitions.hex_e3.hex_a9.Def_CK_CKLaneC2R_CompactCover_S01_g31
import Definitions.hex_6b.hex_b9.Def_CK_CKLaneC2R_CompactCover_S01_g32
import Definitions.hex_8a.hex_7b.Def_CK_CKLaneC2R_CompactCover_S01_g33

namespace CKLaneC2R.CompactCover

theorem strip1_m03 {a z : ℝ} (ha1 : ((1/5 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((3/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((1/4 : ℚ) : ℝ)) (h1 : a ≤ ((9/40 : ℚ) : ℝ)) (h2 : ¬ (a ≤ ((17/80 : ℚ) : ℝ))) (h224 : ¬ (a ≤ ((7/32 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h324 : z ≤ ((217/400 : ℚ) : ℝ)
  · -- left
    by_cases h325 : a ≤ ((71/320 : ℚ) : ℝ)
    · -- left
      by_cases h326 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        by_cases h327 : z ≤ ((1601/8000 : ℚ) : ℝ)
        · -- left
          exact strip1_s032 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h325 h326 h327
        · -- right
          exact strip1_s033 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h325 h326 h327
      · -- right
        exact strip1_s034 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h325 h326
    · -- right
      by_cases h351 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        by_cases h352 : z ≤ ((1601/8000 : ℚ) : ℝ)
        · -- left
          exact strip1_s035 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h325 h351 h352
        · -- right
          exact strip1_s036 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h325 h351 h352
      · -- right
        exact strip1_s037 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h325 h351
  · -- right
    by_cases h376 : z ≤ ((3083/4000 : ℚ) : ℝ)
    · -- left
      exact strip1_s038 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h376
    · -- right
      by_cases h392 : z ≤ ((7079/8000 : ℚ) : ℝ)
      · -- left
        exact strip1_s039 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h376 h392
      · -- right
        by_cases h400 : z ≤ ((15071/16000 : ℚ) : ℝ)
        · -- left
          exact strip1_s040 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h376 h392 h400
        · -- right
          exact strip1_s041 ha1 ha2 hz1 hz2 h0 h1 h2 h224 h324 h376 h392 h400

end CKLaneC2R.CompactCover


