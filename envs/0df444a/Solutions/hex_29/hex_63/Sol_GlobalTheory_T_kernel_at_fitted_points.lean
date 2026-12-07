-- Prove2me | solution 1 for GlobalTheory.T.kernel_at_fitted_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:31.747374+00:00
-- url     : https://prove2.me/submissions/bb1dedd0-4433-4eee-96b1-ed279e44fc40

import Mathlib
import Definitions.hex_06.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelAtFittedPoints
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cb.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelAtFittedPointsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_11.hex_0d.Thm_GlobalTheory_BigTop_Fun_ker_tie
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.BigTop.Fun.Bundle → GlobalTheory.BigTop.Fun.SetAt → GlobalTheory.RowClaim.LinK → GlobalTheory.RowClaim.InjK → GlobalTheory.RowClaim.ConstK → GlobalTheory.RowClaim.Formula2K → GlobalTheory.BigTop.Fun.Ker @GlobalTheory.BigTop.Fun.Comparison₂ := by
  first | exact @GlobalTheory.BigTop.Fun.ker_tie | exact GlobalTheory.BigTop.Fun.ker_tie | (intros; apply GlobalTheory.BigTop.Fun.ker_tie <;> assumption)
end _root_.GlobalTheory.T
