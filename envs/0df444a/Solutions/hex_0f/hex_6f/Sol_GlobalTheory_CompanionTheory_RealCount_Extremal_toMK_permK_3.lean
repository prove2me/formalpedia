-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RealCount.Extremal.toMK_permK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:14:21.679499+00:00
-- url     : https://prove2.me/submissions/b865dd32-4e66-4056-aae0-268b5db9e2cd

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ReciprocityTheory.ChartRestriction.DS.S7.toMK; try unfold permK; try unfold permM; first | rfl | omega | ring | norm_num | simp_all | grind)
