-- Prove2me | solution 3 for QEC.Coding.BDL26RandomPerturbation.radius_two_grid_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:59.101117+00:00
-- url     : https://prove2.me/submissions/8ca2f5be-4c71-4bf6-8f0f-b7b297371649

import Definitions.hex_5d.hex_7f.Def_QEC_Coding_ProbabilisticConstruction_SphericalCap_Measure
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Definitions.hex_b7.hex_c6.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_GridCover
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
theorem solution : Fintype.card (Grid 2) = 125 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold Grid; first | rfl | omega | ring | norm_num | simp_all | grind)
