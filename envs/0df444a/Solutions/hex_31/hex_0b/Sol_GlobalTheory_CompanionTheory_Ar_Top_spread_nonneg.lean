-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.spread_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:44:52.397075+00:00
-- url     : https://prove2.me/submissions/bb3e10f8-d699-4067-ab12-f0c812ba6d19

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_51.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerIdentityAtCutoffStatement
import Definitions.hex_6c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerHeightIdentityExpansionStatement
import Definitions.hex_30.hex_85.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CutoffCoefficientsBoundStatement
import Definitions.hex_ed.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinRootRemainderBoundStatement
import Definitions.hex_91.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousPowerSumDecompositionStatement
import Definitions.hex_05.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalLinRootPowerStatement
import Definitions.hex_98.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DominantPartialSumBoundsStatement
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_df.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerT2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution {Ψ : Type} [Fintype Ψ] {N : ℕ} (hN : 0 < N) (u : Wt Ψ N) : 0 ≤ spread u := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine Finset.sum_nonneg fun τ _ => ?_
  have i₀ : Fin N := ⟨0, hN⟩
  have h1 : u τ i₀ ≤ ⨆ i, u τ i := le_ciSup (Set.finite_range _).bddAbove i₀
  have h2 : (⨅ i, u τ i) ≤ u τ i₀ := ciInf_le (Set.finite_range _).bddBelow i₀
  linarith
end GlobalTheory.CompanionTheory.Ar.Top
