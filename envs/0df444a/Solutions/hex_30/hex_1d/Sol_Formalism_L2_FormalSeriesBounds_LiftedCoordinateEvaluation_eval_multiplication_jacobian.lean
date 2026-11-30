-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.eval_multiplication_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:19:25.173587+00:00
-- url     : https://prove2.me/submissions/b535e593-182f-4756-a4d2-59bc55bc1f78

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_89.hex_33.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_z0P0
import Theorems.hex_86.hex_ba.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_double_multiplication
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
theorem _root_.solution (Y : FBChart C V O dd) (n : ℕ) (k m : Fin dd) :
    evl Y n (J2 Y.B.G k m) = ev ![mm2 Y.B.G n] (JF Y.B.G k m) := by
  unfold evl J2
  rw [ev_ev (z0_1 _ z0P0) (constant_zero_double_multiplication Y n)]
  congr 1
  funext k' j
  fin_cases k'
  exact ev_X (constant_zero_double_multiplication Y n) 0 j
end Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
