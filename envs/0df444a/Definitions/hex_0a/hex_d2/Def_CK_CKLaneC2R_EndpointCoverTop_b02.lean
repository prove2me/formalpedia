-- Prove2me | Definitions.hex_0a.hex_d2.Def_CK_CKLaneC2R_EndpointCoverTop_b02
-- name    : CK_CKLaneC2R_EndpointCoverTop_b02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T10:18:28.947971+00:00
-- url     : https://prove2.me/theorems/0ad230f9-d8ab-4337-9d33-e3a6bad408a7
-- title:
--   Courtade–Kumar proof module `CKLaneC2R.EndpointCover (top part)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC2R.EndpointCover (top part)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC2R.EndpointCover (top part)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC2R.EndpointCover (top part) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC2R/EndpointCover (top part).lean)

import Definitions.hex_99.hex_04.Def_CK_CKLaneC2R_EndpointCover_b02_t02
import Definitions.hex_d8.hex_15.Def_CK_CKLaneC2R_EndpointCover_b02_t03
import Definitions.hex_07.hex_ec.Def_CK_CKLaneC2R_EndpointCover_b03
import Definitions.hex_b6.hex_b7.Def_CK_CKLaneC2R_EndpointCover_b03_t01
namespace CKLaneC2R.EndpointCover

theorem cover_top_002 {a z : ℝ} (ha1 : ((3/20 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((999/1000 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((1 : ℚ) : ℝ)) (hz : z < 1) (h0 : a ≤ ((1149/2000 : ℚ) : ℝ)) (h1 : a ≤ ((1449/4000 : ℚ) : ℝ)) (h2 : a ≤ ((2049/8000 : ℚ) : ℝ)) (h3 : a ≤ ((3249/16000 : ℚ) : ℝ)) (h4 : ¬ (a ≤ ((5649/32000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h1613 : a ≤ ((12147/64000 : ℚ) : ℝ)
  · -- left
    by_cases h1614 : a ≤ ((4689/25600 : ℚ) : ℝ)
    · -- left
      exact cover_sub_012 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h1613 h1614
    · -- right
      exact cover_sub_013 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h1613 h1614
  · -- right
    by_cases h1869 : a ≤ ((25143/128000 : ℚ) : ℝ)
    · -- left
      exact cover_sub_014 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h1613 h1869
    · -- right
      exact cover_sub_015 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h1613 h1869

end CKLaneC2R.EndpointCover


