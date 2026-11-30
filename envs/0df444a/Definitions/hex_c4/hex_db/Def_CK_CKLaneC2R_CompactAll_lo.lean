-- Prove2me | Definitions.hex_c4.hex_db.Def_CK_CKLaneC2R_CompactAll_lo
-- name    : CK_CKLaneC2R_CompactAll_lo
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-05T02:53:32.12866+00:00
-- url     : https://prove2.me/theorems/c4dbc99a-888c-4fdf-85cf-077b7536f66e
-- title:
--   Courtade–Kumar proof module `CKLaneC2R.CompactAll (strips 0-2)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneC2R.CompactAll (strips 0-2)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneC2R.CompactAll (strips 0-2)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneC2R.CompactAll (strips 0-2) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneC2R/CompactAll (strips 0-2).lean)

import Definitions.hex_7b.hex_46.Def_CK_CKLaneC2R_CompactCover_S00
import Definitions.hex_68.hex_9d.Def_CK_CKLaneC2R_CompactCover_S01
import Definitions.hex_d8.hex_67.Def_CK_CKLaneC2R_CompactCover_S02

section
namespace CKLaneC2R

theorem compact_lo_certified {a z : ℝ} (ha1 : (3 / 20 : ℝ) ≤ a) (ha2 : a ≤ 1 / 2)
    (hz1 : (43 / 500 : ℝ) ≤ z) (hz2 : z ≤ 999 / 1000) :
    0 < GeneralCK.Reflection.curvature a (a * z) := by
  have q0 : ((3 / 20 : ℚ) : ℝ) = 3 / 20 := by norm_num
  have q1 : ((1 / 5 : ℚ) : ℝ) = 1 / 5 := by norm_num
  have q2 : ((3 / 10 : ℚ) : ℝ) = 3 / 10 := by norm_num
  have q3 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have q4 : ((7 / 10 : ℚ) : ℝ) = 7 / 10 := by norm_num
  have q5 : ((9 / 10 : ℚ) : ℝ) = 9 / 10 := by norm_num
  have q6 : ((999 / 1000 : ℚ) : ℝ) = 999 / 1000 := by norm_num
  have qz : ((43 / 500 : ℚ) : ℝ) = 43 / 500 := by norm_num
  have hz1' : ((43 / 500 : ℚ) : ℝ) ≤ z := by rw [qz]; exact hz1
  have hz2' : z ≤ ((999 / 1000 : ℚ) : ℝ) := by rw [q6]; exact hz2
  rcases le_or_gt a (1 / 5) with h1 | h1
  · exact CompactCover.strip0 (by rw [q0]; exact ha1) (by rw [q1]; exact h1) hz1' hz2'
  rcases le_or_gt a (3 / 10) with h2 | h2
  · exact CompactCover.strip1 (by rw [q1]; exact h1.le) (by rw [q2]; exact h2) hz1' hz2'
  · exact CompactCover.strip2 (by rw [q2]; exact h2.le) (by rw [q3]; exact ha2) hz1' hz2'

end CKLaneC2R
end


