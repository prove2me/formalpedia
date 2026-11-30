-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.Extremal.toMK_permK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:38:44.717317+00:00
-- url     : https://prove2.me/submissions/a8818d6c-0db4-46a3-ba87-9b9734b2a80f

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
namespace GlobalTheory.CompanionTheory.RealCount.Extremal
theorem _root_.solution (w : Equiv.Perm (Fin n)) : ReciprocityTheory.ChartRestriction.DS.S7.toMK (permK w) = permM w := rfl
end GlobalTheory.CompanionTheory.RealCount.Extremal
