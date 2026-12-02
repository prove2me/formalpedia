-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.jac_mulL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:03:28.398971+00:00
-- url     : https://prove2.me/submissions/b9601bba-75e2-4c51-90eb-ba18416bcea1

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_42.hex_e0.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_pderiv_eval_single
import Theorems.hex_1b.hex_17.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_lg_mulL
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) (n : ℕ) :
    cmp (mulL Y.B.G.F n) (Jac Y.lg) * Jac (mulL Y.B.G.F n) = n • Jac Y.lg := by
  funext k i
  have h := congrArg (pderiv C ((0 : Fin 1), i)) (lg_mulL Y n k)
  rw [pderiv_eval_single (multiplication_constantCoeff_zero Y.B.G n), map_nsmul] at h
  rw [Matrix.mul_apply, Matrix.smul_apply]
  exact h
end Formalism.L2.FormalSeriesBounds.MulLFrob
