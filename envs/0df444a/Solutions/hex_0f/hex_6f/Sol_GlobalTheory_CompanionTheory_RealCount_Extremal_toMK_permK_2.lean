-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RealCount.Extremal.toMK_permK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:20.892483+00:00
-- url     : https://prove2.me/submissions/faaeb6aa-3815-4ec6-ab1d-6aec37add54f

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Definitions.hex_4f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Extremal
variable {n : ℕ}
theorem solution (w : Equiv.Perm (Fin n)) : ReciprocityTheory.ChartRestriction.DS.S7.toMK (permK w) = permM w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
