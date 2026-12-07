-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.first_unit_series_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:51:32.665543+00:00
-- url     : https://prove2.me/submissions/ce8cb61c-b651-40be-a203-5bd08cf8bd4e

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_9c.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_intS_of_mul_eq_one
import Theorems.hex_1a.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_second_coord_mul_inner
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_integral
import Theorems.hex_f4.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_constantCoeff
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_6f.hex_12.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_one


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open FirstUnitSeriesIntegrality
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : FirstUnitSeriesIntegral := by
  intro C _ _ V O _ _ dd Y
  have hP : IntS V (∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1)) :=
    Finset.prod_induction _ (IntS V) (fun a b ha hb => PartialDerivEval.intS_mul ha hb) PartialDerivEval.intS_one
      fun i _ => first_partial_unit_integral Y (i + 1)
  have hP0 : MvPowerSeries.constantCoeff (∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1)) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ => first_partial_unit_constantCoeff Y (i + 1)
  exact intS_of_mul_eq_one (by rw [mul_comm]; exact second_coord_mul_inner Y) hP0 hP
end Formalism.L2.FormalSeriesBounds
