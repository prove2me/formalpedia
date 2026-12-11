-- Prove2me | solution 1 for GlobalTheory.T.base_level_rows_eq_dimension_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T05:02:13.401042+00:00
-- url     : https://prove2.me/submissions/d52ab197-a697-401f-858a-688d3f32c5b2

import Mathlib
import Definitions.hex_ad.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelRowsEqDimensionAll
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelRowsEqDimensionAllStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4d.hex_cd.Thm_GlobalTheory_Fc_Ind_base_level_rows_eq_dimension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Obj D) (c : ℝ) (b : Part D O c), BaseRankDimension D O c b := by
  first | exact @GlobalTheory.Fc.Ind.base_level_rows_eq_dimension | exact GlobalTheory.Fc.Ind.base_level_rows_eq_dimension | (intros; apply GlobalTheory.Fc.Ind.base_level_rows_eq_dimension <;> assumption)
end _root_.GlobalTheory.T
