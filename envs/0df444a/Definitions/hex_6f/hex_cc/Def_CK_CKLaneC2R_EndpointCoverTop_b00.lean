-- Prove2me | Definitions.hex_6f.hex_cc.Def_CK_CKLaneC2R_EndpointCoverTop_b00
-- name    : CK_CKLaneC2R_EndpointCoverTop_b00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T10:45:00.323621+00:00
-- url     : https://prove2.me/theorems/6fcca11d-631e-43fe-b9c5-61f4016902cf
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

import Definitions.hex_b6.hex_5b.Def_CK_CKLaneC2R_EndpointCover_b00
import Definitions.hex_a1.hex_ba.Def_CK_CKLaneC2R_EndpointCover_b00_q00
import Definitions.hex_35.hex_a6.Def_CK_CKLaneC2R_EndpointCover_b00_q01
import Definitions.hex_75.hex_1b.Def_CK_CKLaneC2R_EndpointCover_b00_q02
import Definitions.hex_ef.hex_8f.Def_CK_CKLaneC2R_EndpointCover_b00_q03
import Definitions.hex_60.hex_32.Def_CK_CKLaneC2R_EndpointCover_b01
import Definitions.hex_25.hex_61.Def_CK_CKLaneC2R_EndpointCover_b01_t01
import Definitions.hex_42.hex_77.Def_CK_CKLaneC2R_EndpointCover_b01_t02
namespace CKLaneC2R.EndpointCover

theorem cover_top_000 {a z : ℝ} (ha1 : ((3/20 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((999/1000 : ℚ) : ℝ))
    (hz1 : ((999/1000 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((1 : ℚ) : ℝ)) (hz : z < 1) (h0 : a ≤ ((1149/2000 : ℚ) : ℝ)) (h1 : a ≤ ((1449/4000 : ℚ) : ℝ)) (h2 : a ≤ ((2049/8000 : ℚ) : ℝ)) (h3 : a ≤ ((3249/16000 : ℚ) : ℝ)) (h4 : a ≤ ((5649/32000 : ℚ) : ℝ)) (h5 : a ≤ ((10449/64000 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h6 : a ≤ ((20049/128000 : ℚ) : ℝ)
  · -- left
    by_cases h7 : a ≤ ((39249/256000 : ℚ) : ℝ)
    · -- left
      by_cases h8 : a ≤ ((77649/512000 : ℚ) : ℝ)
      · -- left
        exact cover_sub_000 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h5 h6 h7 h8
      · -- right
        exact cover_sub_001 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h5 h6 h7 h8
    · -- right
      by_cases h263 : a ≤ ((79347/512000 : ℚ) : ℝ)
      · -- left
        exact cover_sub_002 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h5 h6 h7 h263
      · -- right
        exact cover_sub_003 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h5 h6 h7 h263
  · -- right
    by_cases h518 : a ≤ ((40947/256000 : ℚ) : ℝ)
    · -- left
      by_cases h519 : a ≤ ((16209/102400 : ℚ) : ℝ)
      · -- left
        exact cover_sub_004 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h5 h6 h518 h519
      · -- right
        exact cover_sub_005 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h5 h6 h518 h519
    · -- right
      by_cases h774 : a ≤ ((82743/512000 : ℚ) : ℝ)
      · -- left
        exact cover_sub_006 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h5 h6 h518 h774
      · -- right
        exact cover_sub_007 ha1 ha2 hz1 hz2 hz h0 h1 h2 h3 h4 h5 h6 h518 h774

end CKLaneC2R.EndpointCover


