-- Prove2me | solution 1 for FourierJacobi.Algebra.heightExpansion0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:08:20.167545+00:00
-- url     : https://prove2.me/submissions/1aec99f0-04c7-4a96-8783-4cbb9bf100f8

import Definitions.hex_ee.hex_35.Def_FourierJacobi_Algebra_RegionSum
import Definitions.hex_a7.hex_74.Def_FourierJacobi_Algebra_EulerFactors
import Definitions.hex_00.hex_80.Def_FourierJacobi_Algebra_WeylData

set_option autoImplicit false
open FourierJacobi
open FourierJacobi.Algebra
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace FourierJacobi.Algebra
theorem _root_.solution (t a b d : K) :
    weylHeight0 t a b d = evalCoefficients d (whCoeffs0 t a b) := by
  simp only [evalCoefficients, whCoeffs0, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Fin.reduceFinMk, Fin.val_zero, Fin.val_succ]
  unfold weylHeight0 wh0_0 wh0_1 wh0_2 wh0_3 wh0_4
  norm_num
  all_goals grind only
end FourierJacobi.Algebra
