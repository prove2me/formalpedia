-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_flZIncr_isBlockMap_26c6b371cb88
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:34.462036+00:00
-- url     : https://prove2.me/submissions/f221f8c9-59c2-4dc1-a8ab-43361f141afa

import Mathlib
import Definitions.hex_ab.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZArithVar
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_ce.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZArithVar
import Theorems.hex_60.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_flZIncr_eq_d51356719cbe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlZArithVar
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlZArithVar
theorem _root_.solution : IsBlockMap id (flZIncr Ψ N) := by
  rw [flZIncr_eq]
  refine ⟨Function.injective_id, (Equiv.sigmaCongrRight _).injective, fun _ => rfl, fun q _ => ?_⟩
  exact (Equiv.sigmaCongrRight (setIncrEquiv Ψ N)).surjective q
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlZArithVar
