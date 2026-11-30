-- Prove2me | Definitions.hex_86.hex_72.Def_CK_CKLaneC2R_CompactCover_S02_m05
-- name    : CK_CKLaneC2R_CompactCover_S02_m05
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T20:33:48.91725+00:00
-- url     : https://prove2.me/theorems/86727c60-c685-4ce3-943f-c77e0dd00597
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

import Definitions.hex_5e.hex_49.Def_CK_CKLaneC2R_CompactCover_S02_g34
import Definitions.hex_54.hex_0f.Def_CK_CKLaneC2R_CompactCover_S02_g35
import Definitions.hex_25.hex_57.Def_CK_CKLaneC2R_CompactCover_S02_g36
import Definitions.hex_9e.hex_60.Def_CK_CKLaneC2R_CompactCover_S02_g37
import Definitions.hex_36.hex_c4.Def_CK_CKLaneC2R_CompactCover_S02_g38
import Definitions.hex_d4.hex_5b.Def_CK_CKLaneC2R_CompactCover_S02_g39

namespace CKLaneC2R.CompactCover

theorem strip2_m05 {a z : ℝ} (ha1 : ((3/10 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((1/2 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((2/5 : ℚ) : ℝ))) (h534 : a ≤ ((9/20 : ℚ) : ℝ)) (h535 : a ≤ ((17/40 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h536 : a ≤ ((33/80 : ℚ) : ℝ)
  · -- left
    by_cases h537 : z ≤ ((217/400 : ℚ) : ℝ)
    · -- left
      by_cases h538 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        exact strip2_s052 ha1 ha2 hz1 hz2 h0 h534 h535 h536 h537 h538
      · -- right
        exact strip2_s053 ha1 ha2 hz1 hz2 h0 h534 h535 h536 h537 h538
    · -- right
      by_cases h561 : z ≤ ((3083/4000 : ℚ) : ℝ)
      · -- left
        exact strip2_s054 ha1 ha2 hz1 hz2 h0 h534 h535 h536 h537 h561
      · -- right
        exact strip2_s055 ha1 ha2 hz1 hz2 h0 h534 h535 h536 h537 h561
  · -- right
    by_cases h584 : z ≤ ((217/400 : ℚ) : ℝ)
    · -- left
      by_cases h585 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        exact strip2_s056 ha1 ha2 hz1 hz2 h0 h534 h535 h536 h584 h585
      · -- right
        exact strip2_s057 ha1 ha2 hz1 hz2 h0 h534 h535 h536 h584 h585
    · -- right
      by_cases h607 : z ≤ ((3083/4000 : ℚ) : ℝ)
      · -- left
        exact strip2_s058 ha1 ha2 hz1 hz2 h0 h534 h535 h536 h584 h607
      · -- right
        exact strip2_s059 ha1 ha2 hz1 hz2 h0 h534 h535 h536 h584 h607

end CKLaneC2R.CompactCover


