-- Prove2me | solution 3 for QEC.Coding.BDL26RandomPerturbation.snapshotCoordinateExpr_cost
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:03.207712+00:00
-- url     : https://prove2.me/submissions/80c6e695-7de0-480b-9b75-089df22088ff

import Definitions.hex_e6.hex_88.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ExactRealProgram
import Definitions.hex_5a.hex_6d.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_Events
import Definitions.hex_85.hex_88.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_SnapshotQuery
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open BDL26FiniteTannerSquare
open QEC.Coding.ProbabilisticConstruction.SphericalCap
theorem solution (lambda : ℝ) (j : Fin 3) :
    (snapshotCoordinateExpr lambda j).cost = 7 := by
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
  | (try unfold snapshotCoordinateExpr; try unfold lambda; try unfold cost; first | rfl | omega | ring | norm_num | simp_all | grind)
