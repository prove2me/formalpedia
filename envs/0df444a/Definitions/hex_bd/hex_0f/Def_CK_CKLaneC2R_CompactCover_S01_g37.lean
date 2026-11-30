-- Prove2me | Definitions.hex_bd.hex_0f.Def_CK_CKLaneC2R_CompactCover_S01_g37
-- name    : CK_CKLaneC2R_CompactCover_S01_g37
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-04T10:03:18.176697+00:00
-- url     : https://prove2.me/theorems/bd0fcb13-4d33-47ef-a159-4ce390daf2dc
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

import Definitions.hex_6d.hex_cc.Def_CK_CKLaneC2R_Cells_S01_B038
import Definitions.hex_2a.hex_b4.Def_CK_CKLaneC2R_Cells_S01_B009
import Definitions.hex_38.hex_fa.Def_CK_CKLaneC2R_Cells_S01_B013
import Definitions.hex_7a.hex_40.Def_CK_CKLaneC2R_Cells_S01_B014
import Definitions.hex_6e.hex_7a.Def_CK_CKLaneC2R_Cells_S01_B015

namespace CKLaneC2R.CompactCover

theorem strip1_s046 {a z : ℝ} (ha1 : ((1/5 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((3/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((1/4 : ℚ) : ℝ)) (h1 : ¬ (a ≤ ((9/40 : ℚ) : ℝ))) (h419 : a ≤ ((19/80 : ℚ) : ℝ)) (h420 : a ≤ ((37/160 : ℚ) : ℝ)) (h421 : z ≤ ((217/400 : ℚ) : ℝ)) (h422 : ¬ (a ≤ ((73/320 : ℚ) : ℝ))) (h447 : z ≤ ((1257/4000 : ℚ) : ℝ)) (h448 : ¬ (z ≤ ((1601/8000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h459 : z ≤ ((823/3200 : ℚ) : ℝ)
  · -- left
    by_cases h460 : z ≤ ((7317/32000 : ℚ) : ℝ)
    · -- left
      by_cases h461 : z ≤ ((13721/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B038.c767_pos (not_le.mp h422).le h420 (not_le.mp h448).le h461
      · -- right
        exact CKLaneC2R.Cells.S01.B038.c769_pos (not_le.mp h422).le h420 (not_le.mp h461).le h460
    · -- right
      by_cases h462 : z ≤ ((15547/64000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B038.c775_pos (not_le.mp h422).le h420 (not_le.mp h460).le h462
      · -- right
        exact CKLaneC2R.Cells.S01.B038.c777_pos (not_le.mp h422).le h420 (not_le.mp h462).le h459
  · -- right
    by_cases h463 : z ≤ ((9143/32000 : ℚ) : ℝ)
    · -- left
      exact CKLaneC2R.Cells.S01.B009.c186_pos (not_le.mp h422).le h420 (not_le.mp h459).le h463
    · -- right
      exact CKLaneC2R.Cells.S01.B009.c188_pos (not_le.mp h422).le h420 (not_le.mp h463).le h447

theorem strip1_s047 {a z : ℝ} (ha1 : ((1/5 : ℚ) : ℝ) ≤ a) (ha2 : a ≤ ((3/10 : ℚ) : ℝ))
    (hz1 : ((43/500 : ℚ) : ℝ) ≤ z) (hz2 : z ≤ ((999/1000 : ℚ) : ℝ)) (h0 : a ≤ ((1/4 : ℚ) : ℝ)) (h1 : ¬ (a ≤ ((9/40 : ℚ) : ℝ))) (h419 : a ≤ ((19/80 : ℚ) : ℝ)) (h420 : a ≤ ((37/160 : ℚ) : ℝ)) (h421 : z ≤ ((217/400 : ℚ) : ℝ)) (h422 : ¬ (a ≤ ((73/320 : ℚ) : ℝ))) (h447 : ¬ (z ≤ ((1257/4000 : ℚ) : ℝ))) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  by_cases h464 : z ≤ ((3427/8000 : ℚ) : ℝ)
  · -- left
    by_cases h465 : z ≤ ((5941/16000 : ℚ) : ℝ)
    · -- left
      by_cases h466 : z ≤ ((10969/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B013.c271_pos (not_le.mp h422).le h420 (not_le.mp h447).le h466
      · -- right
        exact CKLaneC2R.Cells.S01.B013.c273_pos (not_le.mp h422).le h420 (not_le.mp h466).le h465
    · -- right
      by_cases h467 : z ≤ ((2559/6400 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B013.c279_pos (not_le.mp h422).le h420 (not_le.mp h465).le h467
      · -- right
        exact CKLaneC2R.Cells.S01.B014.c281_pos (not_le.mp h422).le h420 (not_le.mp h467).le h464
  · -- right
    by_cases h468 : z ≤ ((7767/16000 : ℚ) : ℝ)
    · -- left
      by_cases h469 : z ≤ ((14621/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B015.c303_pos (not_le.mp h422).le h420 (not_le.mp h464).le h469
      · -- right
        exact CKLaneC2R.Cells.S01.B015.c305_pos (not_le.mp h422).le h420 (not_le.mp h469).le h468
    · -- right
      by_cases h470 : z ≤ ((16447/32000 : ℚ) : ℝ)
      · -- left
        exact CKLaneC2R.Cells.S01.B015.c311_pos (not_le.mp h422).le h420 (not_le.mp h468).le h470
      · -- right
        exact CKLaneC2R.Cells.S01.B015.c313_pos (not_le.mp h422).le h420 (not_le.mp h470).le h421

end CKLaneC2R.CompactCover


