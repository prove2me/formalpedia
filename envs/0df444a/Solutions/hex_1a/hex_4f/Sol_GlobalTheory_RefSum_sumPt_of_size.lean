-- Prove2me | solution 1 for GlobalTheory.RefSum.sumPt_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:45:33.219295+00:00
-- url     : https://prove2.me/submissions/27e4d0d1-b3cf-40b5-9650-4aed2d49e110

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfWeightNumericalStatement
import Definitions.hex_4f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericalPointOfSizeStatement
import Definitions.hex_88.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPointOfSizeStatement
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfSize
import Theorems.hex_0e.hex_c0.Thm_GlobalTheory_T_numerical_point_of_size
import Theorems.hex_e7.hex_98.Thm_GlobalTheory_T_sum_point_of_weight_numerical
import Theorems.hex_f8.hex_86.Thm_GlobalTheory_T_weight_point_of_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RefSum GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.RefSum
namespace GlobalTheory.RefSum
theorem _root_.solution : Size → SumPt := fun h => GlobalTheory.T.sum_point_of_weight_numerical (GlobalTheory.T.weight_point_of_size h) (GlobalTheory.T.numerical_point_of_size h)
end GlobalTheory.RefSum
