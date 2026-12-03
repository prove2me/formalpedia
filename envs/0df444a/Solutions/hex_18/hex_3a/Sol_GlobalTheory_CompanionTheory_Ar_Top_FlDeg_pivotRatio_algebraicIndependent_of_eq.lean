-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.pivotRatio_algebraicIndependent_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:24:07.433845+00:00
-- url     : https://prove2.me/submissions/048c69e2-5604-409d-99bb-2aa87934e792

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_46.hex_09.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainArithVariety
import Theorems.hex_77.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_pivotRatio_algebraicIndependent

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg GroundTheory.Heights₂.Heights.LowerBoundFree.FlagArithVar
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} {K : Type}
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg
theorem _root_.solution (Ψ : Type) (N : ℕ) (I : Algebra ℚ (ΩFl Ψ N))
    (hI : I = OreLocalization.instAlgebra) :
    @AlgebraicIndependent _ ℚ (ΩFl Ψ N) (pivotRatio ℚ Ψ N) _ _ I := by
  subst hI
  exact pivotRatio_algebraicIndependent ℚ Ψ N
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg
