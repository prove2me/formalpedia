-- Prove2me | Definitions.hex_1e.hex_5c.Def_CK_CKLaneC2R_CompactCover_S01_g30
-- name    : CK_CKLaneC2R_CompactCover_S01_g30
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-02T19:11:05.062284+00:00
-- url     : https://prove2.me/theorems/1e5cfa78-b2bf-4027-9bec-e787bd4358c1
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

import Definitions.hex_f6.hex_01.Def_CK_CKLaneC2R_Cells_S01_B011
import Definitions.hex_6d.hex_5e.Def_CK_CKLaneC2R_Cells_S01_B012
import Definitions.hex_38.hex_fa.Def_CK_CKLaneC2R_Cells_S01_B013

namespace CKLaneC2R.CompactCover

theorem strip1_s037 {a z : ℝ} (ha1 : ((1/5 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((3/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((1/4 : ℚ) : ℝ)) (h1 : a ≤ ((9/40 : ℚ) : ℝ)) (h2 : ¬ (a ≤ ((17/80 : ℚ) : ℝ))) (h224 : ¬ (a ≤ ((7/32 : ℚ) : ℝ))) (h324 : z ≤ ((217/400 : ℚ) : ℝ)) (h325 : ¬ (a ≤ ((71/320 : ℚ) : ℝ))) (h351 : ¬ (z ≤ ((1257/4000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h369 : z ≤ ((3427/8000 : ℚ) : ℝ)
  · -- left
    by_cases h370 : z ≤ ((5941/16000 : ℚ) : ℝ)
    · -- left
      by_cases h371 : z ≤ ((10969/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B011.c227_pos (not_le.mp h325).le h1 (not_le.mp h351).le h371
      · -- right
        exact CKLaneC2R.Cells.S01.B011.c229_pos (not_le.mp h325).le h1 (not_le.mp h371).le h370
    · -- right
      by_cases h372 : z ≤ ((2559/6400 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B011.c235_pos (not_le.mp h325).le h1 (not_le.mp h370).le h372
      · -- right
        exact CKLaneC2R.Cells.S01.B011.c237_pos (not_le.mp h325).le h1 (not_le.mp h372).le h369
  · -- right
    by_cases h373 : z ≤ ((7767/16000 : ℚ) : ℝ)
    · -- left
      by_cases h374 : z ≤ ((14621/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B012.c259_pos (not_le.mp h325).le h1 (not_le.mp h369).le h374
      · -- right
        exact CKLaneC2R.Cells.S01.B013.c261_pos (not_le.mp h325).le h1 (not_le.mp h374).le h373
    · -- right
      by_cases h375 : z ≤ ((16447/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B013.c267_pos (not_le.mp h325).le h1 (not_le.mp h373).le h375
      · -- right
        exact CKLaneC2R.Cells.S01.B013.c269_pos (not_le.mp h325).le h1 (not_le.mp h375).le h324

end CKLaneC2R.CompactCover


