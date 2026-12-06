-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.Fhw.lm_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:41:38.171219+00:00
-- url     : https://prove2.me/submissions/ceb18db9-b002-4ee9-9fdc-bc260a52f693

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_a5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuOfDifferentiableAt
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Theorems.hex_c0.hex_a8.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_diffAt_det
import Theorems.hex_be.hex_33.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_entry_diff
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Fhw
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.Fhw
theorem _root_.solution (j : Fin n) (x : Mat n) : DifferentiableAt ℂ (lm j) x :=
  diffAt_det (fun y : Mat n => y.submatrix (ini j) (ini j)) fun r c => entry_diff _ _ x
end GlobalTheory.CompanionTheory.ModelS.Fhw
