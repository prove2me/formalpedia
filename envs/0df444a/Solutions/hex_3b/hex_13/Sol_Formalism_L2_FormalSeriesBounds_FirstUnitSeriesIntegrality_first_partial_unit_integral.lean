-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.first_partial_unit_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:12:09.002154+00:00
-- url     : https://prove2.me/submissions/e124a925-bcff-4be2-9580-30d585dcc763

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_c6.hex_51.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_double_multiplication_integral
import Theorems.hex_a3.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_constant_zero_multiplication_triple
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution (Y : FBChart C V O dd) (n : ℕ) : IntS V (p1 Y n) := by
  refine intS_ev (constant_zero_multiplication_triple Y n) (fun k j => ?_) Y.intPh1
  fin_cases k
  · exact double_multiplication_integral Y.B.G Y.intF n j
  · exact intS_X _
  · exact intS_X _
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
