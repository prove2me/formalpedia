-- Prove2me | solution 1 for SheetDecomposition.PF.pull_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:14:19.013158+00:00
-- url     : https://prove2.me/submissions/93e6c68c-f935-484b-af0d-65eabd82ba39

import Definitions.hex_2e.hex_82.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPFc
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Theorems.hex_b5.hex_56.Thm_SheetDecomposition_PF_pull_inl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal intNum pointConeMap)
open GlobalTheory.CompanionTheory.Ar
open SheetDecomposition.PF
variable {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)] {K' : Type} [Fintype K'] {ι' : K' → Type}
  [∀ b, Fintype (ι' b)]
namespace SheetDecomposition.PF
theorem _root_.solution : IsPullHerm Sum.inl inlV (cst ι) (cst (Sum.elim ι ι')) := by
  refine ⟨?_, fun z => rfl⟩
  show (0 : K ⊕ K' → ℤ) = AI.I1.pullDeg Sum.inl 0
  rw [pull_inl]
  funext k
  rcases k with k | k <;> rfl
end SheetDecomposition.PF
