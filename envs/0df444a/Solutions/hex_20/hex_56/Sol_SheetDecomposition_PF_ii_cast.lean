-- Prove2me | solution 1 for SheetDecomposition.PF.ii_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:04:33.702442+00:00
-- url     : https://prove2.me/submissions/a0eba131-05f7-4fda-82bc-405234875a7d

import Definitions.hex_2e.hex_82.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPFc
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF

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
theorem _root_.solution {II : IntersectionSystem} (hII : IsIntersectionSystem II) {P : Ideal (MRing ι)} {d d' : ℕ} (σ : Fin d ≃ Fin d')
    (hP : IsArithVar P d') (L : Fin d' → HermLine ι) (hL : ∀ j, IsSmoothHerm (L j)) : II K ι P d (L ∘ σ) = II K ι P d' L := by
  obtain rfl : d = d' := Fin.equiv_iff_eq.1 ⟨σ⟩
  exact (hII K ι).1 P d L σ hP hL
end SheetDecomposition.PF
