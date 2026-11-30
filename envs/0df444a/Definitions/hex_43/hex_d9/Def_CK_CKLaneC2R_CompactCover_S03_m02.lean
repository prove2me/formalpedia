-- Prove2me | Definitions.hex_43.hex_d9.Def_CK_CKLaneC2R_CompactCover_S03_m02
-- name    : CK_CKLaneC2R_CompactCover_S03_m02
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T18:17:31.766335+00:00
-- url     : https://prove2.me/theorems/43d976ed-870c-41b1-9d26-b55e8b5557dc
-- title:
--   Courtade–Kumar proof module `CKLaneC2R.CompactCover.S03 (proof part of strip3)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC2R.CompactCover.S03 (proof part of strip3)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC2R.CompactCover.S03 (proof part of strip3)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC2R.CompactCover.S03 (proof part of strip3) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC2R/CompactCover/S03 (proof part of strip3).lean)

import Definitions.hex_56.hex_34.Def_CK_CKLaneC2R_CompactCover_S03_g13
import Definitions.hex_c2.hex_2c.Def_CK_CKLaneC2R_CompactCover_S03_g14
import Definitions.hex_4a.hex_f0.Def_CK_CKLaneC2R_CompactCover_S03_g15
import Definitions.hex_f8.hex_d6.Def_CK_CKLaneC2R_CompactCover_S03_g16
import Definitions.hex_78.hex_1c.Def_CK_CKLaneC2R_CompactCover_S03_g17
import Definitions.hex_95.hex_d1.Def_CK_CKLaneC2R_CompactCover_S03_g18

namespace CKLaneC2R.CompactCover

theorem strip3_m02 {a z : ℝ} (ha1 : ((1/2 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((7/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : ¬ (a ≤ ((3/5 : ℚ) : ℝ))) (h220 : a ≤ ((13/20 : ℚ) : ℝ)) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h221 : a ≤ ((5/8 : ℚ) : ℝ)
  · -- left
    by_cases h222 : z ≤ ((217/400 : ℚ) : ℝ)
    · -- left
      by_cases h223 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        exact strip3_s019 ha1 ha2 hz1 hz2 h0 h220 h221 h222 h223
      · -- right
        exact strip3_s020 ha1 ha2 hz1 hz2 h0 h220 h221 h222 h223
    · -- right
      by_cases h245 : z ≤ ((3083/4000 : ℚ) : ℝ)
      · -- left
        exact strip3_s021 ha1 ha2 hz1 hz2 h0 h220 h221 h222 h245
      · -- right
        exact strip3_s022 ha1 ha2 hz1 hz2 h0 h220 h221 h222 h245
  · -- right
    by_cases h268 : z ≤ ((217/400 : ℚ) : ℝ)
    · -- left
      by_cases h269 : z ≤ ((1257/4000 : ℚ) : ℝ)
      · -- left
        exact strip3_s023 ha1 ha2 hz1 hz2 h0 h220 h221 h268 h269
      · -- right
        exact strip3_s024 ha1 ha2 hz1 hz2 h0 h220 h221 h268 h269
    · -- right
      by_cases h290 : z ≤ ((3083/4000 : ℚ) : ℝ)
      · -- left
        exact strip3_s025 ha1 ha2 hz1 hz2 h0 h220 h221 h268 h290
      · -- right
        exact strip3_s026 ha1 ha2 hz1 hz2 h0 h220 h221 h268 h290

end CKLaneC2R.CompactCover


