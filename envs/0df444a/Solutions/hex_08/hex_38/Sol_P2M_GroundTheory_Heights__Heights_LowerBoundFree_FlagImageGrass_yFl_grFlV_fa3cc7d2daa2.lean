-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_yFl_grFlV_fa3cc7d2daa2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:28:20.032025+00:00
-- url     : https://prove2.me/submissions/27bce3c5-2cde-4e3b-86b7-945613c11c6a

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hN : j + (N - j) = N)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
theorem _root_.solution (hj : 1 ≤ j) (hjN : j ≤ N - 1) (p : Σ _ : Fin (Fintype.card Ψ), PlIdx j (N - j)) :
    yFl Ψ N (grFlV Ψ N j hj hjN p) =
      algebraMap _ (ΩFl Ψ N) (colsOf (genTop Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2).det := by
  have hs : j - 1 + 1 = j := by omega
  unfold yFl
  congr 1
  rw [← Matrix.det_submatrix_equiv_self (finCongr hs)]
  congr 1
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
