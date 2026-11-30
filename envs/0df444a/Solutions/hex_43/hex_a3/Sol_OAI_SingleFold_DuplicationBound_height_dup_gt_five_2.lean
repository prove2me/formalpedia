-- Prove2me | solution 2 for OAI.SingleFold.DuplicationBound.height_dup_gt_five
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T18:19:01.463986+00:00
-- url     : https://prove2.me/submissions/962e8ccf-cf6b-4e1f-aeec-2ec5e1afa022

-- Generated from openai/math@1581d4c lean/OAI/NumberTheory/SingleFold/Duplication.lean:L190-L202
-- (upload_full_project.md Phase 4): solution for node OAI.SingleFold.DuplicationBound.height_dup_gt_five. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Theorems.hex_7a.hex_dc.Thm_OAI_SingleFold_DuplicationBound_height_dup_strict
import Theorems.hex_5d.hex_ab.Thm_OAI_SingleFold_DuplicationBound_small_points

-- ---- from OAI.NumberTheory.SingleFold.Duplication ----
namespace OAI

namespace SingleFold.DuplicationBound

lemma height_dup_gt_five {x y : ℚ} (he : y^2=x^3-25*x) (hy : y ≠ 0) :
    5 < height (dupX x) := by
  by_cases hH : 5 ≤ height x
  · exact lt_of_le_of_lt hH (height_dup_strict he hy)
  · rcases small_points he (by omega) with h|h|h|h|h|h|h
    all_goals subst x
    · norm_num at he; exact False.elim (hy he)
    · norm_num at he; exact False.elim (hy he)
    · norm_num at he; exact False.elim (hy he)
    · decide +kernel
    · norm_num [height] at hH
    · norm_num [height] at hH
    · norm_num [height] at hH

end SingleFold.DuplicationBound

end OAI

-- ---- platform node ----
open OAI OAI.SingleFold OAI.SingleFold.DuplicationBound


theorem solution : type_of% @_root_.OAI.SingleFold.DuplicationBound.height_dup_gt_five := @_root_.OAI.SingleFold.DuplicationBound.height_dup_gt_five
