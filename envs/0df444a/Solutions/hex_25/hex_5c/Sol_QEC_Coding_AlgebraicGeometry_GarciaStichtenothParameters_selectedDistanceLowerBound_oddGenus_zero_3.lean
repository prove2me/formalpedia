-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters.selectedDistanceLowerBound_oddGenus_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:50.98219+00:00
-- url     : https://prove2.me/submissions/caef4f4f-4db2-4a68-84b4-a526b6eb7492

import Mathlib
import Definitions.hex_c6.hex_25.Def_QEC_Coding_AlgebraicGeometry_Towers_GarciaStichtenothParameters
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
theorem solution :
    selectedDistanceLowerBound (oddGenus 0) = 40883 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold selectedDistanceLowerBound; try unfold oddGenus; first | rfl | simp_all | ring | omega | grind | aesop)
