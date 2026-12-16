-- Prove2me | solution 1 for GlobalTheory.T.numerical_point_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:24:22.887411+00:00
-- url     : https://prove2.me/submissions/0f73800d-f542-4406-ba9d-0b2c060be369

import Mathlib
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericalPointOfSize
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_4f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericalPointOfSizeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_d3.hex_12.Thm_GlobalTheory_RefSum_NumSizes_numPt_of_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RefSum GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Size → NumPt := by
  first | exact @GlobalTheory.RefSum.NumSizes.numPt_of_size | exact GlobalTheory.RefSum.NumSizes.numPt_of_size | (intros; apply GlobalTheory.RefSum.NumSizes.numPt_of_size <;> assumption)
end _root_.GlobalTheory.T
